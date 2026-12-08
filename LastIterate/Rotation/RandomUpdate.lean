module

public import LastIterate.Rotation.Cyclic
public import LastIterate.MeasurableProx
public import LastIterate.Scalar.FiniteChain
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! # Measurable scalar sample updates with a random, not uniform, slope bound -/
public section
namespace LastIterate.Rotation
open Set Filter MeasureTheory
open scoped Topology
variable {Z : Type*} [MeasurableSpace Z]

structure SampleLoss (H : Set ℝ) (μ : Measure Z) (loss : ℝ → Z → ℝ) (L : Z → ℝ) : Prop where
  closed : IsClosed H
  domain_convex : Convex ℝ H
  joint : Measurable (fun q : H × Z ↦ loss q.1 q.2)
  convex : ∀ z, ConvexOn ℝ H (fun v ↦ loss v z)
  lip : ∀ z, LipschitzOnWith (L z).toNNReal (fun v ↦ loss v z) H
  nonneg : ∀ z, 0≤L z
  measurable : Measurable L
  second : MemLp L 2 μ
  anchor : ∃ v∈H, Integrable (loss v) μ

namespace SampleLoss
variable {H : Set ℝ} {μ : Measure Z} {loss : ℝ → Z → ℝ} {L : Z → ℝ}
variable (l : SampleLoss H μ loss L)
include l

theorem objective (z : Z) : ProxObjective H (fun v ↦ loss v z) :=
  ⟨⟨l.anchor.choose,l.anchor.choose_spec.1⟩,l.closed,l.convex z,_,l.lip z⟩

theorem gap_bound (x y : H) (z : Z) : |loss x z-loss y z| ≤ L z*|x.val-y.val| := by
  simpa only [Real.coe_toNNReal _ (l.nonneg z),Real.dist_eq] using (l.lip z).dist_le_mul _ x.2 _ y.2

@[expose] noncomputable def update (η : ℝ) (hη : 0<η) (x : H) (z : Z) : H :=
  ⟨(l.objective z).prox η hη x, ((l.objective z).prox_spec hη x).1⟩

theorem update_exact {η : ℝ} (hη : 0<η) (x : H) (z : Z) :
    IsExactProx H (fun v ↦ loss v z) η x (l.update η hη x z) := (l.objective z).prox_spec hη x

theorem update_move {η : ℝ} (hη : 0<η) (x : H) (z : Z) :
    |(l.update η hη x z:ℝ)-x| ≤ η*L z :=
  (l.objective z).feasibleOrbit_step_le hη (l.nonneg z)
    (fun _ hx _ hy ↦ l.gap_bound ⟨_,hx⟩ ⟨_,hy⟩ z) 0 x

/-- The integer-bounded selection rules eventually coincide pointwise with
the true argmin for each observation. This proves joint measurability even
though L is unbounded and Z need not be standard Borel. -/
theorem update_measurable {η : ℝ} (hη : 0<η) :
    Measurable (fun p : H × Z ↦ l.update η hη p.1 p.2) := by
  let M (p : H × Z) (v : ℝ) := loss v p.2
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
  have hLk : L p.2≤(k:ℝ) := hm'.trans (Nat.cast_le.mpr hk)
  have ht := (hs k p (l.convex _) (l.lip _).continuousOn.lowerSemicontinuousOn (fun v hv ↦ by
    refine ⟨?_,le_rfl⟩
    change loss p.1 p.2-(k:ℝ)*‖v-p.1.val‖ ≤ loss v p.2
    have hdiff := (le_abs_self _).trans (l.gap_bound p.1 ⟨v,hv⟩ p.2)
    rw [abs_sub_comm,← Real.norm_eq_abs] at hdiff
    linarith only [hdiff,mul_le_mul_of_nonneg_right hLk (norm_nonneg (v-p.1.val))])).1
  exact Subtype.ext ((l.update_exact hη _ _).unique ⟨ht.next_mem,ht.minimizes⟩ hη (l.convex _))

theorem integrable_at [IsProbabilityMeasure μ] (x : H) : Integrable (loss x) μ := by
  obtain ⟨v,hv,hi⟩ := l.anchor
  let y : H := ⟨v,hv⟩
  apply (hi.norm.add ((l.second.integrable (by norm_num)).mul_const |x.val-y.val|)).mono'
    (l.joint.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact .of_forall (fun z ↦ (norm_le_norm_add_norm_sub' (loss x z) (loss y z)).trans
    (add_le_add le_rfl (l.gap_bound x y z)))

theorem risk_measurable [IsProbabilityMeasure μ] :
    Measurable (fun x : H ↦ populationRisk μ loss x) := l.joint.stronglyMeasurable.integral_prod_right.measurable

end SampleLoss
end LastIterate.Rotation
