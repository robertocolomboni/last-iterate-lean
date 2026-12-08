module

public import LastIterate.Panel.LocalMotion
public import LastIterate.Panel.LocalExceptions

/-! # Measurability, integrability and the motion exception at one window -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace BigOperators

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem panelMotion_measurable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s j : ℕ} (hj : 0<j) (hn : s+j≤n) :
    Measurable[run.filtration (s+j)] (panelMotion o η W s j) := by
  have hw (i) (hi : i≤s+j) : Measurable[run.filtration (s+j)] (fun ω ↦ (W i ω:E)) :=
    measurable_subtype_coe.comp ((run.adapted i (by omega)).mono (run.filtration.mono hi) le_rfl)
  have hM : Measurable[run.filtration (s+j)] (windowMotion W s j) := by
    let : MeasurableSpace Ω := run.filtration (s+j)
    exact Finset.measurable_range_sup'' (fun i (hi:i≤j) ↦ ((hw (s+i) (by omega)).sub (hw s (by omega))).norm)
  have hR := (o.proxDisplacement_lipschitz (mul_pos (Nat.cast_pos.mpr hj) hη)).continuous.measurable
  exact hM.add (hR.comp (hw s (by omega)))

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem panelMotion_nonneg (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (s : ℕ) {j : ℕ} (hj : 0<j) (ω : Ω) : 0≤panelMotion o η W s j ω := by
  have hr : 0 ≤ o.proxDisplacement (j*η) (W s ω) := by
    rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hj) hη)]; positivity
  exact add_nonneg ((norm_nonneg _).trans (Finset.le_sup' (b:=0) (s:=Finset.range (j+1))
    (fun i ↦ ‖(W (s+i) ω:E)-W s ω‖) (by simp))) hr

omit [IsProbabilityMeasure P] [BorelSpace E] in
theorem panelMotion_aecap (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s j : ℕ} (hj : 0<j) (hn : s+j≤n) : ∀ᵐ ω ∂P, panelMotion o η W s j ω ≤ 12*n*η := by
  filter_upwards [run.dissSize_cap p o hη] with ω hω
  have h := hω s j hj hn
  change max (max _ _) _ ≤ _ at h
  have h₁ := (max_le_iff.mp h).2
  have h₂ := (max_le_iff.mp (max_le_iff.mp h).1).1
  change windowMotion W s j ω + _ ≤ _
  linarith only [h₁,h₂]

/-- Markov at the manuscript scale, deriving every ordinary integrability
condition from the run. The motion moment need only hold in the history
at the prescribed starting date, not after observing auxiliary dates. -/
theorem panel_motion_exception (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s₀ s j : ℕ} (hj : 0<j) (hn : s+j≤n) {C₀ u : ℝ} (hC : 0<C₀) (hu : 0<u)
    (h : P[fun ω ↦ (panelMotion o η W s j ω)^u | run.filtration s₀] ≤ᵐ[P]
      fun _ ↦ (C₀*η*sqrt (j*u))^u) :
    CondSmall P (run.filtration s₀) {ω | (exp 1*C₀)*η*sqrt (j*u) ≤ panelMotion o η W s j ω} (exp (-u)) := by
  have hm := (panelMotion_measurable run o hη hj hn).mono (run.filtration.le _) le_rfl
  have h₀ := panelMotion_nonneg o hη W s hj
  have hi := integrable_bounded_rpow hm h₀ (panelMotion_aecap run p o hη hj hn) hu.le
  simpa only [CondSmall,mul_assoc] using condExp_moment_tail hm h₀ (by positivity : 0<C₀*η*sqrt (j*u)) hu hi h

end LastIterate.Panel
