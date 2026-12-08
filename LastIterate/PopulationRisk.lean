module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Population risk of convex uniformly Lipschitz sample losses

The loss is only required to be jointly measurable on the feasible subtype
times the sample space. Its arbitrary values outside the feasible set play no
role. Integrability everywhere on that set is proved from a single anchor.
The real-valued Bochner integral and the infimum below are total in Lean;
the theorems explicitly discharge the conditions that make them meaningful.
-/

public section

namespace LastIterate

open Set MeasureTheory

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Z] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {G : ℝ}

/-- Input hypotheses on *sample* losses only. Neither integrability at every
point nor any regularity of the population risk is assumed. -/
structure PopulationLossOn (H : Set E) (μ : Measure Z) (loss : E → Z → ℝ) (G : ℝ) : Prop where
  joint_measurable : Measurable (fun p : H × Z ↦ loss p.1 p.2)
  sample_convex : ∀ z, ConvexOn ℝ H (fun x ↦ loss x z)
  sample_lipschitz : ∀ x ∈ H, ∀ y ∈ H, ∀ z, |loss x z - loss y z| ≤ G * ‖x - y‖
  anchor : ∃ a ∈ H, Integrable (loss a) μ

/-- The population risk, not an abstract function supplied by the caller. -/
@[expose] noncomputable def populationRisk (μ : Measure Z) (loss : E → Z → ℝ) (x : E) : ℝ :=
  ∫ z, loss x z ∂μ

/-- The optimal value in equation `risk`. -/
@[expose] noncomputable def optimalRisk (H : Set E) (μ : Measure Z) (loss : E → Z → ℝ) : ℝ :=
  sInf (populationRisk μ loss '' H)

/-- Equation `risk`: population excess above the infimum on the feasible set. -/
@[expose] noncomputable def excessRisk (H : Set E) (μ : Measure Z) (loss : E → Z → ℝ) (x : E) : ℝ :=
  populationRisk μ loss x - optimalRisk H μ loss

/-- Exactly the minimizer set appearing in the manuscript's definition of D. -/
@[expose] noncomputable def riskMinimizers (H : Set E) (μ : Measure Z) (loss : E → Z → ℝ) : Set E :=
  H ∩ populationRisk μ loss ⁻¹' {optimalRisk H μ loss}

theorem PopulationLossOn.integrable [IsFiniteMeasure μ] (p : PopulationLossOn H μ loss G)
    {x : E} (hx : x ∈ H) : Integrable (loss x) μ := by
  obtain ⟨a, ha, hia⟩ := p.anchor
  have hm : Measurable (loss x) := p.joint_measurable.comp
    ((measurable_const (a := (⟨x, hx⟩ : H))).prodMk measurable_id)
  apply (hia.norm.add (integrable_const (G * ‖x - a‖))).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  change ‖loss x z‖ ≤ ‖loss a z‖ + G * ‖x - a‖
  have h := norm_add_le (loss x z - loss a z) (loss a z)
  rw [sub_add_cancel] at h
  calc ‖loss x z‖ ≤ ‖loss x z - loss a z‖ + ‖loss a z‖ := h
       _ ≤ G * ‖x - a‖ + ‖loss a z‖ :=
         add_le_add_left (p.sample_lipschitz x hx a ha z) _
       _ = _ := add_comm _ _

/-- Convexity follows by pointwise convexity and linearity of the integral;
the measure need only be finite in this statement. -/
theorem PopulationLossOn.convexOn [IsFiniteMeasure μ] (p : PopulationLossOn H μ loss G)
    (hH : Convex ℝ H) : ConvexOn ℝ H (populationRisk μ loss) := by
  refine ⟨hH, ?_⟩
  intro x hx y hy a b ha hb hab
  have hi := p.integrable (hH hx hy ha hb hab)
  have hx' := (p.integrable hx).const_mul a
  have hy' := (p.integrable hy).const_mul b
  change (∫ z, loss (a • x + b • y) z ∂μ) ≤
    a * (∫ z, loss x z ∂μ) + b * (∫ z, loss y z ∂μ)
  calc _ ≤ ∫ z, a * loss x z + b * loss y z ∂μ :=
           integral_mono hi (hx'.add hy') (fun z ↦ (p.sample_convex z).2 hx hy ha hb hab)
       _ = _ := by rw [integral_add hx' hy', integral_const_mul, integral_const_mul]

/-- Integrating a pointwise loss difference preserves its uniform bound for
a probability law. The formula is valid without a sign convention on G. -/
theorem PopulationLossOn.abs_risk_sub_le [IsProbabilityMeasure μ]
    (p : PopulationLossOn H μ loss G) {x y : E} (hx : x ∈ H) (hy : y ∈ H) :
    |populationRisk μ loss x - populationRisk μ loss y| ≤ G * ‖x - y‖ := by
  unfold populationRisk
  rw [← integral_sub (p.integrable hx) (p.integrable hy)]
  have h := norm_integral_le_of_norm_le (μ := μ) (f := fun z ↦ loss x z - loss y z)
    (integrable_const (G * ‖x - y‖))
    (Filter.Eventually.of_forall (fun z ↦ p.sample_lipschitz x hx y hy z))
  simpa [Real.norm_eq_abs] using h

theorem PopulationLossOn.lipschitzOnWith [IsProbabilityMeasure μ]
    (p : PopulationLossOn H μ loss G) (hG : 0 ≤ G) :
    LipschitzOnWith G.toNNReal (populationRisk μ loss) H := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  simpa only [Real.coe_toNNReal G hG, dist_eq_norm, Real.norm_eq_abs] using p.abs_risk_sub_le hx hy

section Optimality
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- An attained minimum is the infimum of the full image; no boundedness of H
or global boundedness of the loss is required. -/
theorem optimalRisk_eq_of_min {u : E} (hu : u ∈ H)
    (hmin : IsMinOn (populationRisk μ loss) H u) :
    optimalRisk H μ loss = populationRisk μ loss u := by
  apply IsLeast.csInf_eq
  exact ⟨⟨u, hu, rfl⟩, fun _ ⟨v, hv, he⟩ ↦ he ▸ isMinOn_iff.mp hmin v hv⟩

theorem riskMinimizers_nonempty
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u) :
    (riskMinimizers H μ loss).Nonempty := by
  obtain ⟨u, hu, hmin⟩ := hatt
  exact ⟨u, hu, (optimalRisk_eq_of_min hu hmin).symm⟩

theorem excessRisk_nonneg {x : E} (hx : x ∈ H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u) :
    0 ≤ excessRisk H μ loss x := by
  obtain ⟨u, hu, hmin⟩ := hatt
  exact sub_nonneg.mpr ((optimalRisk_eq_of_min hu hmin).trans_le (isMinOn_iff.mp hmin x hx))

end Optimality

theorem PopulationLossOn.isClosed_riskMinimizers [IsProbabilityMeasure μ]
    (p : PopulationLossOn H μ loss G) (hG : 0 ≤ G) (hH : IsClosed H) :
    IsClosed (riskMinimizers H μ loss) :=
  (p.lipschitzOnWith hG).continuousOn.preimage_isClosed_of_isClosed hH isClosed_singleton

/-- The exact comparator used at the start of the averaged-iterate proof:
in a proper space (in particular Euclidean space), an infimum distance bound
on a closed feasible set gives an actual minimizer within that bound. -/
theorem PopulationLossOn.exists_minimizer_dist_le [IsProbabilityMeasure μ] [ProperSpace E]
    (p : PopulationLossOn H μ loss G) (hG : 0 ≤ G) (hH : IsClosed H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    {x : E} {D : ℝ} (hD : Metric.infDist x (riskMinimizers H μ loss) ≤ D) :
    ∃ u ∈ riskMinimizers H μ loss, ‖x - u‖ ≤ D := by
  obtain ⟨u, hu, hd⟩ := (p.isClosed_riskMinimizers hG hH).exists_infDist_eq_dist
    (riskMinimizers_nonempty hatt) x
  exact ⟨u, hu, by simpa [hd, dist_eq_norm] using hD⟩

/-- In particular the deterministic initial excess is bounded by G D. -/
theorem PopulationLossOn.excessRisk_le_of_infDist_le [IsProbabilityMeasure μ] [ProperSpace E]
    (p : PopulationLossOn H μ loss G) (hG : 0 ≤ G) (hH : IsClosed H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    {x : E} (hx : x ∈ H) {D : ℝ} (hD : Metric.infDist x (riskMinimizers H μ loss) ≤ D) :
    excessRisk H μ loss x ≤ G * D := by
  obtain ⟨u, hu, hd⟩ := p.exists_minimizer_dist_le hG hH hatt hD
  have hm : populationRisk μ loss u = optimalRisk H μ loss := hu.2
  unfold excessRisk
  rw [← hm]
  exact (le_abs_self _).trans ((p.abs_risk_sub_le hx hu.1).trans
    (mul_le_mul_of_nonneg_left hd hG))

end LastIterate
