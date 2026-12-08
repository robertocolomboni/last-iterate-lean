module
public import LastIterate.Refined.EnvelopeBlock

/-! Control the actual forecast by the scaled Moreau envelope at the
terminal iterate, then telescope across the full comparison interval. -/
@[expose] public section
namespace LastIterate.Refined
open Set Real MeasureTheory ProbabilityTheory Refinement Panel Cross
variable {Ω Z : Type*} [MeasurableSpace Z] {d n : ℕ} {H : Set (Euc d)} {η : ℝ}
    {μ : Measure Z} {loss : Euc d → Z → ℝ} {W : ℕ → Ω → H}

noncomputable def terminalEnvelope {F : Euc d → ℝ} (o : ProxObjective H F) (hη : 0<η)
    (W : ℕ → Ω → H) (n j : ℕ) (w : Ω) :=
  envelopeAt (scaleObjective o hη) (scaledPath η W n w) j

theorem terminalEnvelope_antitone {F : Euc d → ℝ} (o : ProxObjective H F) (hη : 0<η)
    (W : ℕ → Ω → H) (n : ℕ) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (w : Ω) :
    terminalEnvelope o hη W n j w≤terminalEnvelope o hη W n i w := by
  have hi' : 0<(i:ℝ) := Nat.cast_pos.mpr hi
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr (hi.trans_le hij)
  simp only [terminalEnvelope,envelopeAt,dite_eq_left hi',dite_eq_left hj']
  exact moreau_antitone _ hi' (Nat.cast_le.mpr hij) _

theorem forecast_envelope_error (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {j : ℕ} (hj : 0<j) (hjn : j≤n) {K u : ℝ} (hK : 0≤K) (hu : 0≤u) (w : Ω)
    (hm : panelMotion o η W (n-j) j w≤K*η*sqrt (j*u)) :
    |forecastValue o hη W n (n-j) w-(terminalEnvelope o hη W n j w-optimalRisk H μ loss/η)|
      ≤ 2*(4*K)^2*u := by
  let q := o.feasibleOrbit hη j (W (n-j) w)
  let B := 4*K*sqrt u
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hjs := sqrt_pos.mpr hj'
  have ht := mul_pos hj' hη
  obtain ⟨hs,hd⟩ := anchor_geometry o hη W hj hjn hK w hm
  have hh := envelope_sandwich o ht q.2 hd hs
  have e₁ : (B/sqrt j)*(B*η*sqrt j)+(j*η)*(B/sqrt j)^2/2=3*η*B^2/2 := by
    rw [div_pow,sq_sqrt hj'.le]
    field_simp [hjs.ne',hj'.ne']
    ring
  have e₂ : (B*η*sqrt j)^2/(2*(j*η))=η*B^2/2 := by
    rw [mul_pow (B*η),sq_sqrt hj'.le];field_simp [hj'.ne',hη.ne']
  change populationRisk μ loss q-_≤_ ∧ _≤populationRisk μ loss q+_ at hh
  rw [e₁,e₂] at hh
  have eB : B^2=(4*K)^2*u := by rw [show B=4*K*sqrt u by rfl,mul_pow,sq_sqrt hu]
  rw [mul_assoc 2,← eB]
  simp only [forecastValue,show n-(n-j)=j by omega,terminalEnvelope,scaledPath,
    rescale_envelope o hη hj',excessRisk]
  rw [← div_eq_inv_mul,sub_div,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hη,div_le_iff₀ hη]
  change |populationRisk μ loss q-moreau o (j*η) ht (W n w)|≤_
  apply abs_le.mpr
  constructor <;> nlinarith only [hh.1,hh.2,mul_nonneg hη.le (sq_nonneg B)]

theorem variation_by_envelopes (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {s t J : ℕ} (ht : 0<t) (htJ : t≤J) (hJn : s+J≤n)
    {v err : ℝ} (hv : 0≤v) (herr : err≤v/12) (w : Ω)
    (hearly : forecastVariation o hη W n s (n-s-J) w≤v/12)
    (hmid : ∀j,t≤j → j≤J →
      |forecastValue o hη W n (n-j) w-(terminalEnvelope o hη W n j w-optimalRisk H μ loss/η)|≤err) :
    forecastVariation o hη W n s (n-s-t) w≤v/4+
      (terminalEnvelope o hη W n t w-terminalEnvelope o hη W n J w) := by
  let V a := forecastValue o hη W n a w
  let M j := terminalEnvelope o hη W n j w
  have hM {a b : ℕ} (ha : 0<a) (hab : a≤b) : M b≤M a := terminalEnvelope_antitone o hη W n ha hab w
  have hpos := hM ht htJ
  apply Finset.sup'_le
  intro i hi
  have hi' : i≤n-s-t := by simpa using hi
  change |V (s+i)-V s|≤v/4+(M t-M J)
  by_cases h : s+i≤n-J
  · have h₁ := (within_variation o hη W n s J (Nat.le_add_right ..) h w).trans hearly
    change |V (s+i)-V s|≤v/12 at h₁
    linarith only [h₁,hpos,hv]
  · let j := n-(s+i)
    have ha : n-j=s+i := by dsimp [j];omega
    have hj : t≤j := by dsimp [j];omega
    have hj' : j≤J := by dsimp [j];omega
    have h₀ := (within_variation o hη W n s J (by omega : s≤n-J) le_rfl w).trans hearly
    have h₁ := hmid j hj hj'
    have h₂ := hmid J htJ le_rfl
    change |V (n-J)-V s|≤v/12 at h₀
    change |V (n-j)-(M j-optimalRisk H μ loss/η)|≤err at h₁
    rw [ha] at h₁
    change |V (n-J)-(M J-optimalRisk H μ loss/η)|≤err at h₂
    have ha := hM (ht.trans_le hj) hj'
    have hb := hM ht hj
    rw [abs_le] at h₀ h₁ h₂ ⊢
    constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,ha,hb,herr,hpos]

end LastIterate.Refined
