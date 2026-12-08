module
public import LastIterate.Refinement.SelectedRowFourth
/-! Real donor and receiver fourth moments when the bound is supplied
only on the actual reveal cell; nothing is assumed for paths where the
grid in question did not open. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} {d n : ℕ} {H K : Set (Euc d)} {f : Euc d → ℝ} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem run_row_measurable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ) {N : ℕ} (hn : N≤n) :
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    Measurable (lagVector X n N) ∧ Measurable (noiseMean G P X n N) ∧ Measurable (lagResidual G P X n N) := by
  intro G X
  have hm := (GridRecords.meanStart_measurable (n:=n) (N:=0) (G:=G) X
    (fun i hi ↦ scaledPath_adapted run rec hrec hi) (by omega : 2*0≤N) hn).mono (G.le _) le_rfl
  have hX := (scaledPath_adapted run rec hrec (le_refl n)).mono (G.le n) le_rfl
  have hv : Measurable (lagVector X n N) := (hX.sub hm).const_smul (sqrt (N:ℝ))⁻¹
  have hM : Measurable (noiseMean G P X n N) := by
    have h1 := (blockSum_adapted («K»:=G) (lagIncrement run rec hrec N) (n:=n) (a:=n-N) (k:=N)
      (by omega) (fun t ht ↦ (lagIncrement_facts run hη rec hrec N ht).1)).mono (G.le _) le_rfl
    rw [show noiseMean G P X n N=fun w ↦ _ from funext (noiseMean_eq_sum run rec hrec N)]
    exact h1.const_smul (sqrt (N:ℝ))⁻¹
  exact ⟨hv,hM,hM.sub hv⟩

theorem opening_fourths (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (o : ProxObjective K f) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {s N : ℕ} (hp : 0<N) (hs : s+N≤n) (E : Set Ω) (L : ℝ) :
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let Q w := (rowRadius o X n N w)^4/(N:ℝ)^2
    let V w := ‖lagVector X n N w‖^4
    let Y w := ‖lagResidual G P X n N w‖^4
    Integrable Q P → (∀ᵐ w ∂P,w∈E → P[Q | G s] w≤L) →
    Integrable V P ∧ Integrable Y P ∧ ∀ᵐ w ∂P,w∈E → P[V | G s] w≤16*L ∧ P[Y | G s] w≤8*(80+16*L) := by
  intro G X Q V Y hQ hL
  have hn : N≤n := by omega
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨hmv,hmm,hmy⟩ := run_row_measurable run hη rec hrec hn
  let M w := ‖noiseMean G P X n N w‖^4
  have hV w : V w≤16*Q w := by
    have hv := lagVector_diameter X hp hn w
    have hD := (norm_nonneg _).trans (lagDiameter_spec X n N w (Nat.zero_le N))
    have hR : lagDiameter X n N w≤rowRadius o X n N w := by
      apply le_add_of_nonneg_right; rw [o.proxDisplacement_eq hN]; positivity
    have hd := hv.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ)≤2)) (sqrt_nonneg _))
    have hz := pow_le_pow_left₀ (norm_nonneg _) hd 4
    have he : (sqrt (N:ℝ))^4=(N:ℝ)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hN.le]
    rw [div_pow,mul_pow,he] at hz
    simpa only [V,Q,mul_div_assoc,show (2:ℝ)^4=16 by norm_num] using hz
  have hiV : Integrable V P := (hQ.const_mul 16).mono' (hmv.norm.pow_const (4:ℕ)).aestronglyMeasurable
    (.of_forall fun w ↦ by simpa [V,Real.norm_of_nonneg (by positivity : 0≤‖lagVector X n N w‖^4)] using hV w)
  have hiM : Integrable M P := (integrable_const ((2*n:ℝ)^4)).mono' (hmm.norm.pow_const (4:ℕ)).aestronglyMeasurable
    ((noise_norm4_cap run hη rec hrec hn).mono fun w hw ↦ by simpa [M,Real.norm_of_nonneg (by positivity : 0≤‖noiseMean G P X n N w‖^4)] using hw)
  have hY w : Y w≤8*(M+V) w := norm_sub_fourth _ _
  have hiY : Integrable Y P := ((hiM.add hiV).const_mul 8).mono' (hmy.norm.pow_const (4:ℕ)).aestronglyMeasurable
    (.of_forall fun w ↦ by simpa [Y,Real.norm_of_nonneg (by positivity : 0≤‖lagResidual G P X n N w‖^4)] using hY w)
  refine ⟨hiV,hiY,?_⟩
  have h1 := condExp_mono (m:=G s) hiV (hQ.smul (16:ℝ)) (.of_forall hV)
  have h2 := condExp_mono (m:=G s) hiY ((hiM.add hiV).smul (8:ℝ)) (.of_forall hY)
  filter_upwards [h1,h2,condExp_smul (μ:=P) (16:ℝ) Q (G s),condExp_smul (μ:=P) (8:ℝ) (M+V) (G s),
    condExp_add hiM hiV (G s),noise_fourth_at run hη rec hrec hp hs,hL] with w h1 h2 e₁ e₂ e₃ hm hr
  intro hw
  rw [e₁,Pi.smul_apply,smul_eq_mul] at h1
  rw [e₂,Pi.smul_apply,smul_eq_mul,e₃,Pi.add_apply] at h2
  change P[M | G s] w≤80 at hm
  constructor <;> linarith only [h1,h2,hm,hr hw]
end LastIterate.Refinement
