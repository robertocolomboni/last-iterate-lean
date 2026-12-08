module
public import LastIterate.Refinement.LagNorms
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem norm_sub_fourth (a b : Euc d) : ‖a-b‖^4 ≤ 8*(‖a‖^4+‖b‖^4) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 4
  have h1 : (‖a‖+‖b‖)^2≤2*(‖a‖^2+‖b‖^2) := by nlinarith only [sq_nonneg (‖a‖-‖b‖)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith only [h,h2,sq_nonneg (‖a‖^2-‖b‖^2)]

variable {K : Set (Euc d)} {f : Euc d → ℝ}
theorem selected_row_fourths (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (o : ProxObjective K f) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    (τ N : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration run.filtration rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hNm : Measurable[hτ.measurableSpace] N) (hN : ∀ w,0<N w ∧ τ w+N w≤n) :
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let R w := (rowRadius o X n (N w) w/sqrt (N w))^4
    let v w := lagVector X n (N w) w
    let m w := noiseMean G P X n (N w) w
    let y w := lagResidual G P X n (N w) w
    Integrable R P → ∀ L : ℝ,(P[R | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ L) →
      (P[fun w ↦ ‖v w‖^4 | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ 16*L) ∧
      (P[fun w ↦ ‖m w‖^4 | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ 80) ∧
      (P[fun w ↦ ‖y w‖^4 | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ 8*(80+16*L)) := by
  intro G X R v m y hR L hL
  have hn w : N w≤n := by have := hN w; omega
  have hNm' := hNm.mono hτ.measurableSpace_le le_rfl
  have hmXi i (hi : i≤n) : Measurable (X i) := (scaledPath_adapted run rec hrec hi).mono (G.le i) le_rfl
  have hvm k (hk : k≤n) : Measurable (lagVector X n k) := by
    have hm := (GridRecords.meanStart_measurable (n:=n) (N:=0) (G:=G) X
      (fun i hi ↦ scaledPath_adapted run rec hrec hi) (by omega : 2*0≤k) hk).mono (G.le _) le_rfl
    exact ((hmXi n le_rfl).sub hm).const_smul (sqrt (k:ℝ))⁻¹
  have hmm k (hk : k≤n) : Measurable (noiseMean G P X n k) := by
    have hb := (blockSum_adapted («K»:=G) (lagIncrement run rec hrec k) (n:=n) (a:=n-k) (k:=k)
      (by omega) (fun t ht ↦ (lagIncrement_facts run hη rec hrec k ht).1)).mono (G.le _) le_rfl
    have he : noiseMean G P X n k=fun w ↦ (sqrt k)⁻¹ • blockSum (lagIncrement run rec hrec k) (n-k) k w :=
      funext (noiseMean_eq_sum run rec hrec k)
    rw [he]; exact hb.const_smul (sqrt (k:ℝ))⁻¹
  have hvme : Measurable (fun w ↦ ‖v w‖^4) := measurable_selected_lag hNm' (fun k w ↦ ‖lagVector X n k w‖^4)
    (·≤n) hn (fun k hk ↦ (hvm k hk).norm.pow_const (4:ℕ))
  have hmme : Measurable (fun w ↦ ‖m w‖^4) := measurable_selected_lag hNm' (fun k w ↦ ‖noiseMean G P X n k w‖^4)
    (·≤n) hn (fun k hk ↦ (hmm k hk).norm.pow_const (4:ℕ))
  have hyme : Measurable (fun w ↦ ‖y w‖^4) := measurable_selected_lag hNm' (fun k w ↦ ‖lagResidual G P X n k w‖^4)
    (·≤n) hn (fun k hk ↦ ((hmm k hk).sub (hvm k hk)).norm.pow_const (4:ℕ))
  have hvle w : ‖v w‖^4≤16*R w := by
    have hh := lagVector_diameter X (hN w).1 (hn w) w
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hh 4
    have hrad : lagDiameter X n (N w) w≤rowRadius o X n (N w) w := by
      apply le_add_of_nonneg_right; rw [o.proxDisplacement_eq (Nat.cast_pos.mpr (hN w).1)]; exact norm_nonneg _
    have hD := (norm_nonneg _).trans (lagDiameter_spec X n (N w) w (Nat.zero_le _))
    have hratio := div_le_div_of_nonneg_right hrad (sqrt_nonneg (N w:ℝ))
    have h := pow_le_pow_left₀ (div_nonneg hD (sqrt_nonneg _)) hratio 4
    change ‖lagVector X n (N w) w‖^4≤16*(rowRadius o X n (N w) w/sqrt (N w))^4
    rw [mul_div_assoc,mul_pow] at hpow; linarith only [hpow,h]
  let V w := ‖v w‖^4
  let M w := ‖m w‖^4
  let Y w := ‖y w‖^4
  have hiV : Integrable V P := (hR.const_mul 16).mono' hvme.aestronglyMeasurable
    (.of_forall fun w ↦ by simpa [V,Real.norm_of_nonneg (by positivity : 0≤‖v w‖^4)] using hvle w)
  have hiM : Integrable M P := by
    apply (integrable_const ((2*n:ℝ)^4)).mono' hmme.aestronglyMeasurable
    have hall := ae_all_iff.mpr (fun k ↦ ae_all_iff.mpr (fun hk : k≤n ↦ noise_norm4_cap run hη rec hrec hk))
    filter_upwards [hall] with w hw; simpa only [M,m,Real.norm_of_nonneg (by positivity : 0≤‖noiseMean G P X n (N w) w‖^4)] using hw (N w) (hn w)
  have hdomY w : Y w≤8*(M w+V w) := norm_sub_fourth (m w) (v w)
  have hiY : Integrable Y P := ((hiM.add hiV).const_mul 8).mono' hyme.aestronglyMeasurable
    (.of_forall fun w ↦ by simpa only [Pi.add_apply,Y,Real.norm_of_nonneg (by positivity : 0≤‖y w‖^4)] using hdomY w)
  have hcv : P[V|hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ 16*L := by
    have hc := condExp_mono (m:=hτ.measurableSpace) hiV (hR.smul (16:ℝ)) (.of_forall hvle)
    filter_upwards [hc,condExp_smul (μ:=P) (16:ℝ) R hτ.measurableSpace,hL] with w z e h
    rw [e,Pi.smul_apply,smul_eq_mul] at z; linarith only [z,h]
  have hcm := noise_fourth_at_stop run hη rec hrec τ N hτ hNm hN
  refine ⟨hcv,hcm,?_⟩
  have hz := condExp_mono (m:=hτ.measurableSpace) hiY ((hiM.add hiV).smul (8:ℝ)) (.of_forall hdomY)
  filter_upwards [hz,condExp_smul (μ:=P) (8:ℝ) (M+V) hτ.measurableSpace,condExp_add hiM hiV hτ.measurableSpace,hcm,hcv]
    with w z e₁ e₂ hm4 hv4
  change P[M|hτ.measurableSpace] w≤80 at hm4
  rw [e₁,Pi.smul_apply,smul_eq_mul,e₂,Pi.add_apply] at z; exact z.trans (by linarith only [hm4,hv4])
end LastIterate.Refinement
