module
public import LastIterate.DeterministicProx
public import LastIterate.PopulationRisk

public section
namespace LastIterate
open MeasureTheory

/-- The deterministic proximal conclusion for the actual Dirac population
risk, using precisely the paper's choice of a nearest minimizer. -/
theorem ExactProximalRun.dirac_population_bound {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [ProperSpace E] [MeasurableSpace Z]
    {H : Set E} {loss : E → Z → ℝ} {η G D : ℝ} {n : ℕ} {W : ℕ → E} (z₀ : Z)
    (p : PopulationLossOn H (Measure.dirac z₀) loss G)
    (run : ExactProximalRun H (fun x ↦ loss x z₀) W η n)
    (hn : 0 < n) (hη : 0 < η) (hG : 0 ≤ G) (hH : IsClosed H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk (Measure.dirac z₀) loss) H u)
    (hD : Metric.infDist (W 0) (riskMinimizers H (Measure.dirac z₀) loss) ≤ D) :
    excessRisk H (Measure.dirac z₀) loss (W n) ≤ min (D*G) (D^2/(2*n*η)) := by
  obtain ⟨u, hu, hd⟩ := p.exists_minimizer_dist_le hG hH hatt hD
  have hval {x : E} (hx : x ∈ H) : populationRisk (Measure.dirac z₀) loss x = loss x z₀ := by
    have hm : Measurable (loss x) := p.joint_measurable.comp
      ((measurable_const (a := (⟨x,hx⟩ : H))).prodMk measurable_id)
    exact integral_dirac' _ _ hm.stronglyMeasurable
  have hopt : populationRisk (Measure.dirac z₀) loss u = optimalRisk H (Measure.dirac z₀) loss := hu.2
  rw [excessRisk, ← hopt, hval hu.1, hval (run.feasible _ le_rfl)]
  exact run.last_iterate_le_min_of_dist hη hn hu.1 hG (fun x hx y hy ↦ p.sample_lipschitz x hx y hy z₀) hd

end LastIterate
