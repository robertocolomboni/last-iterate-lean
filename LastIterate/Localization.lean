module

public import LastIterate.Trajectory
public import LastIterate.PopulationRisk

/-! Deterministic motion localizes both the risk and all sampled loss
differences, even when the feasible set has infinite diameter. -/

public section
namespace LastIterate
open MeasureTheory

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Z] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {G η D : ℝ}
    {n : ℕ} {W : ℕ → E} {L : ℕ → E → ℝ}

omit [NormedSpace ℝ E] [MeasurableSpace E] in
theorem HasSteps.dist_comparator_le (hs : HasSteps H W L η G n)
    (hη : 0 ≤ η) (hG : 0 ≤ G) (hw : ∀ i < n, W i ∈ H) {u : E}
    (hD : ‖W 0 - u‖ ≤ D) {t : ℕ} (ht : t ≤ n) :
    ‖W t - u‖ ≤ t * (η * G) + D :=
  (norm_sub_le_norm_sub_add_norm_sub (W t) (W 0) u).trans
    (add_le_add (hs.from_start hη hG hw ht) hD)

/-- The estimate is uniform over *every* sample z, not just at the next
observation. This also supplies integrability under an independent copy. -/
theorem HasSteps.sample_gap_le (hs : HasSteps H W L η G n) (p : PopulationLossOn H μ loss G)
    (hη : 0 ≤ η) (hG : 0 ≤ G) (hw : ∀ i ≤ n, W i ∈ H) {u : E} (hu : u ∈ H)
    (hD : ‖W 0 - u‖ ≤ D) {t : ℕ} (ht : t ≤ n) (z : Z) :
    |loss (W t) z - loss u z| ≤ G * (t * (η * G) + D) :=
  (p.sample_lipschitz _ (hw t ht) _ hu z).trans
    (mul_le_mul_of_nonneg_left (hs.dist_comparator_le hη hG (fun i hi ↦ hw i hi.le) hD ht) hG)

/-- Equation deterministic-risk-bound, for the actual integral and infimum.
The distance bound concerns the full minimizer set, not a chosen witness. -/
theorem HasSteps.population_excess_cap [IsProbabilityMeasure μ] [ProperSpace E]
    (hs : HasSteps H W L η G n) (p : PopulationLossOn H μ loss G)
    (hη : 0 ≤ η) (hG : 0 ≤ G) (hw : ∀ i ≤ n, W i ∈ H) (hH : IsClosed H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    (hD : Metric.infDist (W 0) (riskMinimizers H μ loss) ≤ D) {t : ℕ} (ht : t ≤ n) :
    excessRisk H μ loss (W t) ≤ D*G + t*η*G^2 := by
  unfold excessRisk
  apply hs.excess_cap hη hG hw (fun _ hx _ hy ↦ p.abs_risk_sub_le hx hy) _ ht
  simpa only [excessRisk, mul_comm G D] using
    p.excessRisk_le_of_infDist_le hG hH hatt (hw 0 (Nat.zero_le _)) hD

/-- Integrability of B_t (appendix, averaged iterate). Both the sample at
which the loss is evaluated and its dependence on the trajectory are
arbitrary here: bounded differences are enough, before using independence. -/
theorem integrable_sample_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (p : PopulationLossOn H μ loss G) (hη : 0 ≤ η) (hG : 0 ≤ G)
    {w : ℕ → Ω → H} {z : ℕ → Ω → Z} {u : H} {t : ℕ} (ht : t ≤ n)
    {s : Ω → Z} (hw : Measurable (w t)) (hm : Measurable s)
    (hD : ∀ᵐ ω ∂P, ‖(w 0 ω : E) - (u : E)‖ ≤ D)
    (hs : ∀ᵐ ω ∂P, HasSteps H (fun i ↦ (w i ω : E))
      (fun i v ↦ loss v (z i ω)) η G n) :
    Integrable (fun ω ↦ loss (w t ω) (s ω) - loss u (s ω)) P := by
  have hmeas := (p.joint_measurable.comp (hw.prodMk hm)).sub
    (p.joint_measurable.comp ((measurable_const (a := u)).prodMk hm))
  apply (integrable_const (μ := P) (G * (t * (η * G) + D))).mono' hmeas.aestronglyMeasurable
  filter_upwards [hs, hD] with ω hω hinit
  exact hω.sample_gap_le p hη hG (fun i _ ↦ (w i ω).property) u.property hinit ht (s ω)

end LastIterate
