module

public import LastIterate.Levels.CountingEvents
public import LastIterate.Applications.Truncated

/-! The samplewise infimum in the truncated approximation is a finite measurable
lower bound, even on an unbounded nonempty hypothesis domain. -/

public section
namespace LastIterate
open TopologicalSpace MeasureTheory Set

/-- The infimum of a continuous family over a separable metric space can be
computed over a single dense sequence. The family need only be bounded
below separately for each observation. -/
theorem measurable_sample_iInf {A Z : Type*} [MetricSpace A] [SeparableSpace A]
    [Nonempty A] [MeasurableSpace Z] {f : A → Z → ℝ}
    (hm : ∀ x, Measurable (f x)) (hc : ∀ z, Continuous (fun x ↦ f x z))
    (hb : ∀ z, BddBelow (range (fun x ↦ f x z))) :
    Measurable (fun z ↦ ⨅ x, f x z) := by
  let a := denseSeq A
  have he (z : Z) : (⨅ x, f x z) = ⨅ i : ℕ, f (a i) z := by
    have hbd : BddBelow (range (fun i ↦ f (a i) z)) := by
      obtain ⟨b,h⟩ := hb z
      exact ⟨b,fun _ ⟨i,hi⟩ ↦ hi ▸ h ⟨a i,rfl⟩⟩
    apply le_antisymm
    · exact le_ciInf (fun i ↦ ciInf_le (hb z) (a i))
    · apply le_ciInf
      intro x
      let S := {u : A | (⨅ i, f (a i) z) ≤ f u z}
      have hs : IsClosed S := isClosed_le continuous_const (hc z)
      have hsub : range a ⊆ S := by
        rintro _ ⟨i,rfl⟩
        exact ciInf_le hbd i
      exact closure_minimal hsub hs ((denseRange_denseSeq A) x)
  simpa only [funext he] using Measurable.iInf (fun i : ℕ ↦ hm (a i))

/-- In the manuscript's sampling model, the true sample infimum is a
measurable real lower bound and can therefore be used as the truncation. -/
theorem PopulationLossOn.sample_infimum_measurable {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [MeasurableSpace Z] {H : Set E} {μ : Measure Z}
    {loss : E → Z → ℝ} {G : ℝ} (p : PopulationLossOn H μ loss G)
    (hb : ∀ z, BddBelow (range (fun x : H ↦ loss x z))) :
    Measurable (fun z ↦ ⨅ x : H, loss x z) ∧
      ∀ (z : Z) (x : H), (⨅ u : H, loss u z) ≤ loss x z := by
  obtain ⟨x,hx,_⟩ := p.anchor
  let _ : Nonempty H := ⟨⟨x,hx⟩⟩
  refine ⟨measurable_sample_iInf (fun u : H ↦
    p.joint_measurable.comp (measurable_const.prodMk measurable_id)) (fun z ↦ ?_) hb,
    fun z u ↦ ciInf_le (hb z) u⟩
  apply LipschitzWith.continuous (K := G.toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq,Subtype.dist_eq,dist_eq_norm]
  exact (p.sample_lipschitz u u.2 v v.2 z).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

end LastIterate
