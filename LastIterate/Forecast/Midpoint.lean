module

public import LastIterate.Forecast.Slope

/-! Comparing the initial segment, the residual at the midpoint, and the
variation over the remaining dates without any deterministic slope bound
in the rate. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

theorem forecastVariation_mono (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (n s : ℕ) {a b : ℕ} (hab : a≤b) (w : Ω) :
    forecastVariation o hη W n s a w ≤ forecastVariation o hη W n s b w := by
  apply Finset.sup'_le
  intro i hi
  have hh : i ≤ a := by simpa using hi
  exact Finset.le_sup' (fun i ↦ |forecastValue o hη W n (s+i) w-forecastValue o hη W n s w|)
    (s := Finset.range (b+1)) (by simpa using hh.trans hab)

theorem forecastVariation_splice (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (n s h q : ℕ) (w : Ω) :
    forecastVariation o hη W n s (h+q) w ≤
      forecastVariation o hη W n s h w+forecastVariation o hη W n (s+h) q w := by
  let V := fun t ↦ forecastValue o hη W n t w
  let M := fun t i ↦ forecastVariation o hη W n t i w
  have hsup (t i k : ℕ) (hk : k ≤ i) : |V (t+k)-V t| ≤ M t i :=
    Finset.le_sup' (fun j ↦ |V (t+j)-V t|) (s := Finset.range (i+1)) (by simpa using hk)
  apply Finset.sup'_le
  intro i hi
  have hi' : i ≤ h+q := by simpa using hi
  by_cases hl : i≤h
  · exact (hsup s h i hl).trans (le_add_of_nonneg_right (forecastVariation_nonneg o hη W ..))
  have h₁ := hsup (s+h) q (i-h) (by omega)
  rw [show s+h+(i-h)=s+i by omega] at h₁
  have h₂ := hsup s h h le_rfl
  have h₃ := abs_add_le (V (s+i)-V (s+h)) (V (s+h)-V s)
  rw [sub_add_sub_cancel] at h₃
  change |V (s+i)-V s| ≤ M s h+M (s+h) q
  linarith only [h₁,h₂,h₃]

theorem forecast_midpoint_bounds (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (s : ℕ) {N : ℕ} (hN : 0<N) (w : Ω) :
    let h := N/2
    let k := N-h
    let e := scaledTracking o hη W s N w
    let σ := midpointSlope o hη N (W s w)
    forecastVariation o hη W (s+N) s h w ≤ 3*σ*e+6*e^2 ∧
      scaledResidual o η k (W (s+h) w) ≤ σ+2*e := by
  intro h k e σ
  have hk : 0<k := by dsimp [k,h];omega
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hle : k≤N := Nat.sub_le ..
  have hrat : (N:ℝ)/k ≤ 2 := (div_le_iff₀ hk').mpr (by exact_mod_cast
    (show N≤2*k by dsimp [k,h];omega))
  have hroot : sqrt ((N:ℝ)/k) ≤ 2 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [hrat]⟩
  let l := supportSlope H (populationRisk μ loss) (o.orbit η hη (W s w) h)
  have hl : 0≤l := Metric.infDist_nonneg
  have he : 0≤e := div_nonneg ((trackingError_ge_iff o hη W _ _ _ _).mpr
    ⟨0,Nat.zero_le _,norm_nonneg _⟩) (by positivity)
  have ⟨h₁,h₂⟩ := forecast_checkpoint o hη W s (N := N) (h := h) (by dsimp [h];omega) w
  change forecastVariation o hη W (s+N) s h w ≤ 3*(l*sqrt N*e+((N:ℝ)/k)*e^2) at h₁
  change scaledResidual o η k (W (s+h) w) ≤ sqrt k*l+sqrt ((N:ℝ)/k)*e at h₂
  change _ ≤ 3*(sqrt N*l)*e+6*e^2 ∧ _ ≤ sqrt N*l+2*e
  exact ⟨by nlinarith only [h₁,mul_le_mul_of_nonneg_right hrat (sq_nonneg e)],
    h₂.trans (add_le_add (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr hle)) hl)
      (mul_le_mul_of_nonneg_right hroot he))⟩

variable [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {n : ℕ} {seed : InitialInformation Ω} {W : ℕ → Ω → H}
    {z : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure P] in
theorem FiniteSampleRun.midpointSlope_data
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) (N : ℕ) {s : ℕ} (hs : s≤n) :
    let σ := fun w ↦ midpointSlope o hη N (W s w)
    (∀ w,0≤σ w) ∧ Measurable[run.filtration s] σ ∧ ∀ w, σ w≤sqrt N := by
  intro σ
  have hm : Measurable[run.filtration s] (fun w ↦ supportSlope H (populationRisk μ loss)
      (o.feasibleOrbit hη (N/2) (W s w))) :=
    o.slope_measurable.comp ((o.feasibleOrbit_measurable hη (N/2)).comp (run.adapted s hs))
  refine ⟨fun _ ↦ mul_nonneg (sqrt_nonneg _) Metric.infDist_nonneg,measurable_const.mul hm,?_⟩
  intro w
  have hh := o.slope_le_lipschitz (p.lipschitzOnWith (by norm_num)) (o.feasibleOrbit hη (N/2) (W s w))
  simpa only [σ,midpointSlope,ProxObjective.feasibleOrbit,toNNReal_one,NNReal.coe_one,mul_one] using
    mul_le_mul_of_nonneg_left hh (sqrt_nonneg (N:ℝ))

end LastIterate
