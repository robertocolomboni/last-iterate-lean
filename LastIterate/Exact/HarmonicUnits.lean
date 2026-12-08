module
public import LastIterate.Exact.CondatExternal
public import LastIterate.Exact.PopulationSmooth
public import LastIterate.Exact.Coupling
/-! Multiply the smooth population objective by eta (unit stepsize).
Finite-time potentials are integrable on feasible random states in a ball;
neither the feasible set nor the losses need be bounded. -/
@[expose] public section
namespace LastIterate.Exact
open Set MeasureTheory Refinement
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : Set E} {f : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem Condat.potential_continuousOn (o : ProxObjective H f) (t : ℝ) :
    ContinuousOn (potential o t) H := by
  by_cases ht : 0<t
  · rw [show potential o t=moreau o t ht by funext x; simp [potential,ht]]
    exact (continuous_iff_continuousAt.mpr (fun x ↦ (envelope_hasGradientAt o ht x).hasFDerivAt.continuousAt)).continuousOn
  · rw [show potential o t=f by funext x; simp [potential,ht]]
    exact o.lipschitz.choose_spec.continuousOn

theorem Condat.potential_integrable {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω} [IsProbabilityMeasure M]
    (o : ProxObjective H f) (t : ℝ) {W : Ω → H} (hm : Measurable W) {w : E} {R : ℝ}
    (hR : ∀ᵐ ω ∂M, ‖(W ω:E)-w‖≤R) : Integrable (fun ω ↦ potential o t (W ω)) M := by
  let K := H∩Metric.closedBall w R
  have hk : IsCompact K := (isCompact_closedBall w R).inter_left o.closed
  have hc := potential_continuousOn o t
  obtain ⟨C,hC⟩ := hk.bddAbove_image (hc.norm.mono (show K⊆H from inter_subset_left))
  apply Integrable.of_bound (hc.domRestrict.measurable.comp hm).aestronglyMeasurable C
  filter_upwards [hR] with ω h
  exact hC (mem_image_of_mem _ ⟨(W ω).2,by simpa [Metric.mem_closedBall,dist_eq_norm] using h⟩)

namespace EnvelopeData
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : E → Z → ℝ} {G η : ℝ} (P : EnvelopeData H μ loss G)

theorem scaledObj (hη : 0<η) (hc : Convex ℝ H) :
    ProxObjective H (fun x ↦ η*populationRisk μ (P.env hη) x) := by
  have o := (P.surrogate hη).proxObjective P.bound_nonneg hc P.closed
  obtain ⟨L,hL⟩ := o.lipschitz
  exact ⟨o.nonempty,o.closed,o.convex.smul hη.le,_,(lipschitzWith_smul η).comp_lipschitzOnWith hL⟩

def pot (hη : 0<η) (hc : Convex ℝ H) (k : ℕ) (x : E) :=
  Condat.potential (P.scaledObj hη hc) (2*(k:ℝ)) x

theorem fresh_pot_integrable (hη : 0<η) (hc : Convex ℝ H) (k : ℕ) (x : H) :
    Integrable (fun z ↦ P.pot hη hc k (P.update hη x z)) μ := by
  apply Condat.potential_integrable _ _ ((P.update_joint hη).comp (measurable_const.prodMk measurable_id)) (w:=(x:E)) (R:=η*G)
  exact .of_forall fun z ↦ (norm_sub_rev ..).le.trans (P.displacement hη x.2 z)
end EnvelopeData
end
end LastIterate.Exact
