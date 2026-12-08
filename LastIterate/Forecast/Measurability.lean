module

public import LastIterate.Forecast.BlockData

/-! Measurability, integrability caps, and pulling a predictable scale
through a conditional pth moment. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem condExp_past_scaled_moment (hm : m≤mΩ) {R X : Ω → ℝ}
    (hR : Measurable[m] R) (hX : Measurable X) (hR₀ : ∀ w, 0≤R w) (hX₀ : ∀ w, 0≤X w)
    {A B C v : ℝ} (hRc : ∀ w, R w≤A) (hXc : ∀ᵐ w ∂P, X w≤B) (hC : 0≤C) (hv : 0≤v)
    (hc : P[fun w ↦ (X w)^v | m] ≤ᵐ[P] fun _ ↦ C^v) :
    Integrable (fun w ↦ (R w*X w)^v) P ∧
      P[fun w ↦ (R w*X w)^v | m] ≤ᵐ[P] fun w ↦ (R w*C)^v := by
  have hXc' := hXc.mono fun w hw ↦ (mul_le_mul_of_nonneg_right (hRc w) (hX₀ w)).trans
    (mul_le_mul_of_nonneg_left hw ((hR₀ w).trans (hRc w)))
  have hprod := integrable_bounded_rpow ((hR.mono hm le_rfl).mul hX) (fun w ↦ mul_nonneg (hR₀ w) (hX₀ w))
    hXc' hv
  have he : (fun w ↦ (R w*X w)^v) = (fun w ↦ (R w)^v)*(fun w ↦ (X w)^v) := by
    funext w
    exact mul_rpow (hR₀ w) (hX₀ w)
  refine ⟨hprod,?_⟩
  change Integrable (fun w ↦ (R w*X w)^v) P at hprod
  rw [he] at hprod ⊢
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := P) (hR.pow_const v).stronglyMeasurable
    hprod (integrable_bounded_rpow hX hX₀ hXc hv), hc] with w h₁ h₂
  rw [h₁,mul_rpow (hR₀ w) hC]
  exact mul_le_mul_of_nonneg_left h₂ (rpow_nonneg (hR₀ w) _)

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure P] in
theorem FiniteSampleRun.forecastValue_adapted
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {s : ℕ} (hs : s ≤ n) (t : ℕ) :
    Measurable[run.filtration s] (forecastValue o hη W t s) := by
  have hR := (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith (by norm_num)).continuousOn).measurable
  exact ((hR.comp ((o.feasibleOrbit_measurable hη (t-s)).comp (run.adapted s hs))).sub_const _).div_const _

omit [IsProbabilityMeasure P] in
theorem FiniteSampleRun.forecastVariation_measurable
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) (t : ℕ) {s h : ℕ} (hs : s+h≤n) :
    Measurable (forecastVariation o hη W t s h) := by
  have hm (i) (hi : i≤n) := (run.forecastValue_adapted p o hη hi t).mono (run.filtration.le i) le_rfl
  exact Finset.measurable_range_sup'' (fun i (hi : i ≤ h) ↦
    continuous_abs.measurable.comp ((hm (s+i) (by omega)).sub (hm s (by omega))))

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem forecastVariation_nonneg (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (t s h : ℕ) (w : Ω) : 0 ≤ forecastVariation o hη W t s h w :=
  (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |forecastValue o hη W t (s+i) w-forecastValue o hη W t s w|)
    (s := Finset.range (h+1)) (b := 0) (by simp))

omit [IsProbabilityMeasure P] [BorelSpace E] in
theorem FiniteSampleRun.forecastVariation_cap
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) :
    ∀ᵐ w ∂P, ∀ s h, s+h≤n → forecastVariation o hη W n s h w ≤ 2*n := by
  filter_upwards [run.forecast_jump p o hη] with w hstep
  intro s h htotal
  let V := fun t ↦ forecastValue o hη W n t w
  have hh (i : ℕ) (hi : i≤h) : |V (s+i)-V s| ≤ 2*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := hstep (s+i) (by omega)
      have h₂ := ih (by omega)
      have h₃ := abs_add_le (V (s+i+1)-V (s+i)) (V (s+i)-V s)
      rw [sub_add_sub_cancel] at h₃
      change |V (s+i+1)-V (s+i)| ≤ 2 at h₁
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [h₁,h₂,h₃]
  apply Finset.sup'_le
  intro i hi
  have hi' : i≤h := by simpa using hi
  exact (hh i hi').trans (by gcongr;omega)

end LastIterate
