module
public import LastIterate.MeasurableProx
public import LastIterate.AverageExpectation
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Continuous

/-! Sample-dependent Lipschitz slopes in an arbitrary finite-dimensional
Hilbert space; no bound on the domain or on individual offsets. -/
public section
namespace LastIterate.Moments
open MeasureTheory Set Filter
open scoped Topology
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace Z]
    {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {L : Z → ℝ}

structure SampleObjective (H : Set E) (μ : Measure Z) (loss : E → Z → ℝ) (L : Z → ℝ) : Prop where
  closed : IsClosed H
  domain_convex : Convex ℝ H
  joint : Measurable (fun q : H × Z ↦ loss q.1 q.2)
  convex : ∀ z, ConvexOn ℝ H (fun v ↦ loss v z)
  lip : ∀ z, LipschitzOnWith (L z).toNNReal (fun v ↦ loss v z) H
  nonneg : ∀ z, 0≤L z
  measurable : Measurable L
  second : MemLp L 2 μ
  anchor : ∃ v∈H, Integrable (loss v) μ

namespace SampleObjective
variable (l : SampleObjective H μ loss L)
include l

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem gap (x y : H) (z : Z) : |loss x z-loss y z|≤L z*‖x.val-y.val‖ := by
  simpa only [dist_eq_norm,Real.norm_eq_abs,Real.coe_toNNReal _ (l.nonneg z)] using
    (l.lip z).dist_le_mul _ x.2 _ y.2

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem integrable_at [IsProbabilityMeasure μ] (x : H) : Integrable (loss x) μ := by
  obtain ⟨v,hv,hi⟩ := l.anchor
  let y : H := ⟨v,hv⟩
  apply (hi.norm.add ((l.second.integrable (by norm_num)).mul_const ‖x.val-y.val‖)).mono'
    (l.joint.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact .of_forall (fun z ↦ (norm_le_norm_add_norm_sub' (loss x z) (loss y z)).trans
    (add_le_add le_rfl (l.gap x y z)))

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem objective (z : Z) : ProxObjective H (fun v ↦ loss v z) :=
  ⟨⟨l.anchor.choose,l.anchor.choose_spec.1⟩,l.closed,l.convex z,_,l.lip z⟩

@[expose] noncomputable def update {η : ℝ} (hη : 0<η) (x : H) (z : Z) : H :=
  ⟨(l.objective z).prox η hη x,((l.objective z).prox_spec hη x).1⟩

omit [BorelSpace E] in
theorem update_exact {η : ℝ} (hη : 0<η) (x : H) (z : Z) :
    IsExactProx H (fun v ↦ loss v z) η x (l.update hη x z) := (l.objective z).prox_spec hη x

omit [BorelSpace E] in
theorem update_model {η : ℝ} (hη : 0<η) (x : H) (z : Z) :
    ProximalModelStep H η (L z) x (l.update hη x z) (fun v ↦ loss v z) (fun v ↦ loss v z) := by
  refine ⟨x.2,(l.update hη x z).2,l.convex z,(l.update_exact hη x z).2,fun v hv ↦ ⟨?_,le_rfl⟩⟩
  have h := (le_abs_self _).trans (l.gap x ⟨v,hv⟩ z)
  rw [norm_sub_rev] at h
  linarith only [h]

/-- Joint selection using integer slope cutoffs. For every parameter the
selected rules eventually equal the unique exact prox. -/
theorem update_measurable {η : ℝ} (hη : 0<η) :
    Measurable (fun p : H × Z ↦ l.update hη p.1 p.2) := by
  let M (p : H × Z) (v : E) := loss v p.2
  have hm : Measurable (fun p : (H × Z) × H ↦ M p.1 p.2) :=
    l.joint.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hselect (k : ℕ) := exists_measurable_modelStep (G := (k:ℝ)) l.domain_convex l.closed
    ⟨l.anchor.choose,l.anchor.choose_spec.1⟩ M M Prod.fst measurable_fst hη hm
  choose T hT hs using hselect
  apply measurable_of_tendsto_metrizable hT
  apply tendsto_pi_nhds.mpr
  intro p
  obtain ⟨m,hm'⟩ := exists_nat_ge (L p.2)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with k hk
  have hLk := hm'.trans (Nat.cast_le.mpr hk)
  have ht := (hs k p (l.convex _) (l.lip _).continuousOn.lowerSemicontinuousOn (fun v hv ↦ by
    refine ⟨?_,le_rfl⟩
    change loss p.1 p.2-(k:ℝ)*‖v-p.1.val‖≤loss v p.2
    have h := (le_abs_self _).trans (l.gap p.1 ⟨v,hv⟩ p.2)
    rw [norm_sub_rev] at h
    linarith only [h,mul_le_mul_of_nonneg_right hLk (norm_nonneg (v-p.1.val))])).1
  exact Subtype.ext ((l.update_exact hη _ _).unique ⟨ht.next_mem,ht.minimizes⟩ hη (l.convex _))

end SampleObjective
end LastIterate.Moments
