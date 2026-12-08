module
public import LastIterate.Spectral.Fixed
/-! Uniform integrability for a possibly unbounded start-measurable lag:
bound the *difference*, without assuming a population minimizer or
integrability of the random lag. -/
public section
namespace LastIterate.Spectral
open Real Set MeasureTheory Filter ProbabilityTheory Refinement
variable {d : ℕ} {H : Set (Euc d)} {f : Euc d → ℝ}
theorem center_move (o : ProxObjective H f) (hL : ∀ x∈H,∀ y∈H,|f x-f y|≤‖x-y‖)
    {a η : ℝ} (hη : 0<η) (ha : η≤a) {x y : Euc d} (hx : x∈H) (hy : y∈H) (hd : ‖y-x‖≤η) :
    |envelopeAt o y a-envelopeAt o x a|≤2*η := by
  have hp := hη.trans_le ha
  have dir (x y : Euc d) (hx : x∈H) (hd : ‖y-x‖≤η) : envelopeAt o y a-envelopeAt o x a≤2*η := by
    let p := o.prox a hp x
    let r := o.proxDisplacement a x
    have hr : r=‖x-p‖ := o.proxDisplacement_eq hp x
    have hr₀ : 0≤r := hr ▸ norm_nonneg _
    have hc : r≤a := prox_cap o hL hp hx
    have hn := norm_sub_le_norm_sub_add_norm_sub y x p
    have hs := pow_le_pow_left₀ (norm_nonneg _) (hn.trans (add_le_add hd hr.symm.le)) 2
    have ht := moreau_test o hp y (o.prox_spec hp x).1
    have hpen : ‖y-p‖^2/(2*a)≤r^2/(2*a)+2*η := by
      rw [show r^2/(2*a)+2*η=(r^2+(2*η)*(2*a))/(2*a) by rw [add_div,mul_div_cancel_right₀ _ (by positivity)]]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [hs,mul_le_mul_of_nonneg_left hc hη.le,mul_le_mul_of_nonneg_left ha hη.le]
    simp only [envelopeAt,dite_eq_left hp]
    change moreau o a hp y-(f p+r^2/(2*a))≤2*η
    linarith only [ht,hpen]
  exact abs_le.mpr ⟨by linarith only [dir y x hy ((norm_sub_rev ..).le.trans hd)],dir x y hx hd⟩

theorem parameter_move (o : ProxObjective H f) (hL : ∀ x∈H,∀ y∈H,|f x-f y|≤‖x-y‖)
    {a η : ℝ} (hη : 0<η) (ha : η≤a) {x : Euc d} (hx : x∈H) :
    |envelopeAt o x a-envelopeAt o x (a+η)|≤η := by
  have hp := hη.trans_le ha
  have hq := add_pos hp hη
  let r := o.proxDisplacement (a+η) x
  let p := o.prox (a+η) hq x
  have hr : r=‖x-p‖ := o.proxDisplacement_eq hq x
  have hr₀ : 0≤r := hr ▸ norm_nonneg _
  have hc : r≤a+η := prox_cap o hL hq hx
  have hanti := moreau_antitone o hp (le_add_of_nonneg_right hη.le) x
  simp only [envelopeAt,dite_eq_left hp,dite_eq_left hq,abs_of_nonneg (sub_nonneg.mpr hanti)]
  have ht := moreau_test o hp x (o.prox_spec hq x).1
  change moreau o a hp x≤f p+‖x-p‖^2/(2*a) at ht
  rw [←hr] at ht
  have hpen : r^2/(2*a)-r^2/(2*(a+η))≤η := by
    have he : r^2/(2*a)-r^2/(2*(a+η))=η*r^2/(2*a*(a+η)) := by field_simp;ring
    rw [he,div_le_iff₀ (by positivity)]
    have h₂ := pow_le_pow_left₀ hr₀ hc 2
    have h₃ : r^2≤2*a*(a+η) := by nlinarith only [h₂,mul_le_mul_of_nonneg_right ha hq.le]
    nlinarith only [mul_le_mul_of_nonneg_left h₃ hη.le]
  change moreau o a hp x-(f p+r^2/(2*(a+η)))≤η
  linarith only [ht,hpen]

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {n : ℕ} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
omit [IsProbabilityMeasure P] in
theorem gap_uniform (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) :
    ∀ᵐ w ∂P,∀ s h l : ℕ,0<l → s+h≤n →
      |value o η W (s+h) l w-value o η W s (h+l) w|≤3*η*h := by
  have hL x (hx : x∈H) y (hy : y∈H) : |populationRisk μ loss x-populationRisk μ loss y|≤‖x-y‖ := by simpa using p.abs_risk_sub_le hx hy
  filter_upwards [run.steps] with w hs
  intro s h
  induction h with
  | zero => simp
  | succ h ih =>
    intro l hl hn
    have hn' : s+h<n := by omega
    have hmot := hs.motion hη.le zero_le_one hn' (W (s+h) w).2
    rw [mul_one] at hmot
    let a := η*l
    have ha : η≤a := le_mul_of_one_le_right hη.le (Nat.one_le_cast.mpr hl)
    have hcenter := center_move o hL hη ha (W (s+h) w).2 (W ((s+h)+1) w).2 hmot
    have hpara := parameter_move o hL hη ha (W (s+h) w).2
    have e : a+η=η*(l+1:ℕ) := by dsimp [a];push_cast;ring
    rw [e] at hpara
    let V := value o η W
    change |V ((s+h)+1) l w-V (s+h) l w|≤2*η at hcenter
    change |V (s+h) l w-V (s+h) (l+1) w|≤η at hpara
    have hrec := ih (l+1) (by omega) hn'.le
    change |V (s+h) (l+1) w-V s (h+(l+1)) w|≤_ at hrec
    rw [show h+(l+1)=h+1+l by omega] at hrec
    rw [show s+(h+1)=(s+h)+1 by omega]
    have h₁ := abs_sub_le (V ((s+h)+1) l w) (V (s+h) l w) (V (s+h) (l+1) w)
    have h₂ := abs_sub_le (V ((s+h)+1) l w) (V (s+h) (l+1) w) (V s (h+1+l) w)
    change |V ((s+h)+1) l w-V s (h+1+l) w|≤_
    push_cast;linarith only [h₁,h₂,hcenter,hpara,hrec]
end LastIterate.Spectral
