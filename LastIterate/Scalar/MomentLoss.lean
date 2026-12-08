module
public import LastIterate.Scalar.EnvelopeStep
public import LastIterate.PopulationRisk
public import Mathlib.MeasureTheory.Function.L2Space

/-! The scalar extension has a random Lipschitz bound with finite second
moment; it does not require bounded absolute losses or a uniform bound
on Lipschitz constants. -/
@[expose] public section
namespace LastIterate.Scalar
open Set MeasureTheory Real
variable {a b η : ℝ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {loss : ℝ → Z → ℝ} {L : Z → ℝ}

structure MomentLoss (a b : ℝ) (μ : Measure Z) (loss : ℝ → Z → ℝ) (L : Z → ℝ) : Prop where
  joint : Measurable (fun q : Ivl a b × Z ↦ loss q.1 q.2)
  convex : ∀ z, ConvexOn ℝ (Icc a b) (fun x ↦ loss x z)
  lip : ∀ z, LipschitzOnWith (L z).toNNReal (fun x ↦ loss x z) (Icc a b)
  nonneg : ∀ z, 0 ≤ L z
  measurable : Measurable L
  second : MemLp L 2 μ
  anchor : ∃ u ∈ Icc a b, Integrable (loss u) μ

namespace MomentLoss
variable (l : MomentLoss a b μ loss L)
include l

theorem integral_lip [IsProbabilityMeasure μ] : Integrable L μ := l.second.integrable (by norm_num)

theorem integral_sq : Integrable (fun z ↦ L z^2) μ := (memLp_two_iff_integrable_sq l.measurable.aestronglyMeasurable).mp l.second

theorem gap_control (x y : Ivl a b) (z : Z) : |loss x z-loss y z| ≤ L z*(b-a) := by
  have h := (l.lip z).dist_le_mul _ x.2 _ y.2
  rw [Real.coe_toNNReal _ (l.nonneg z),Real.dist_eq,Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [x.2.1,y.2.2],by linarith [x.2.2,y.2.1]⟩) (l.nonneg z))

theorem integrable [IsProbabilityMeasure μ] (x : Ivl a b) : Integrable (loss x) μ := by
  obtain ⟨y,hy,hI⟩ := l.anchor
  have hm := l.joint.comp (measurable_const (a:=x) |>.prodMk measurable_id)
  apply (hI.norm.add (l.integral_lip.mul_const (b-a))).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall; intro z
  have h := l.gap_control x ⟨y,hy⟩ z
  exact (norm_le_norm_add_norm_sub' (loss x z) (loss y z)).trans (add_le_add le_rfl h)

theorem risk_convex [IsProbabilityMeasure μ] : ConvexOn ℝ (Icc a b) (populationRisk μ loss) := by
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy s t hs ht hst
  let w : Ivl a b := ⟨s • x+t • y,(convex_Icc a b) hx hy hs ht hst⟩
  have hs' := (l.integrable ⟨x,hx⟩).const_mul s
  have ht' := (l.integrable ⟨y,hy⟩).const_mul t
  change (∫ z, loss w z ∂μ) ≤ s*(∫ z,loss x z ∂μ)+t*(∫ z,loss y z ∂μ)
  calc _ ≤ ∫ z,s*loss x z+t*loss y z ∂μ := integral_mono (l.integrable w) (hs'.add ht')
          (fun z ↦ (l.convex z).2 hx hy hs ht hst)
       _ = _ := by rw [integral_add hs' ht',integral_const_mul,integral_const_mul]

theorem risk_lipschitz [IsProbabilityMeasure μ] : LipschitzWith (∫ z,L z ∂μ).toNNReal (fun x : Ivl a b ↦ populationRisk μ loss x) := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  have hI := l.integrable x; have hJ := l.integrable y
  rw [Real.coe_toNNReal _ (integral_nonneg l.nonneg),Real.dist_eq,populationRisk,populationRisk,← integral_sub hI hJ]
  apply (abs_integral_le_integral_abs).trans
  calc _ ≤ ∫ z,L z*dist x y ∂μ := integral_mono (hI.sub hJ).abs (l.integral_lip.mul_const _)
         (fun z ↦ by change |loss x z-loss y z| ≤ L z*dist (x:ℝ) (y:ℝ)
                     simpa only [Real.dist_eq,Real.coe_toNNReal _ (l.nonneg z)] using (l.lip z).dist_le_mul _ x.2 _ y.2)
       _ = _ := integral_mul_const ..

theorem risk_monotone_above [IsProbabilityMeasure μ] {p : Ivl a b} (hmin : IsMinOn (populationRisk μ loss) (Icc a b) p)
    {x y : Ivl a b} (hx : p≤x) (hy : x≤y) : populationRisk μ loss x ≤ populationRisk μ loss y := by
  have hs : (x:ℝ)∈segment ℝ (p:ℝ) y := by
    rw [segment_eq_Icc (show (p:ℝ)≤(y:ℝ) from hx.trans hy)]; exact ⟨hx,hy⟩
  have h := l.risk_convex.le_on_segment p.2 y.2 hs
  rwa [max_eq_right (isMinOn_iff.mp hmin _ y.2)] at h

noncomputable def map (η : ℝ) (p x : Ivl a b) (z : Z) : Ivl a b :=
  let d : Data a b := (slice (l.lip z).continuousOn,η*L z,x)
  ⟨upper p η d,p.2.1.trans (upper_spec p η d).1,(upper_spec p η d).2.1⟩

theorem map_measurable (η : ℝ) (p : Ivl a b) : Measurable (fun t : Ivl a b × Z ↦ l.map η p t.1 t.2) := by
  let f (z : Z) := slice (l.lip z).continuousOn
  have hf (x : Ivl a b) : Measurable (fun z ↦ f z x) :=
    l.joint.comp ((measurable_const (a:=x)).prodMk measurable_id)
  exact (comparison_map p η f (fun z ↦ η*L z) hf (measurable_const.mul l.measurable)).1.subtype_mk

theorem map_monotone (η : ℝ) (p : Ivl a b) (z : Z) : Monotone (fun x ↦ l.map η p x z) :=
  upper_monotone p η _ _

theorem floor_le (η : ℝ) (p x : Ivl a b) (z : Z) : p ≤ l.map η p x z :=
  (upper_spec p η _).1

theorem dominates (η : ℝ) (p x y v : Ivl a b) (z : Z) (hy : y≤x)
    (hv : Allowed η (η*L z) (slice (l.lip z).continuousOn) y v) : v ≤ l.map η p x z :=
  (upper_greatest p η _).2 (.inr ⟨(y,v),⟨hy,hv⟩,rfl⟩)

theorem map_descent (hη : 0<η) (p x : Ivl a b) (z : Z) :
    2*η*(loss x z-loss p z) ≤ ((x:ℝ)-p)^2-((l.map η p x z:ℝ)-p)^2+5*(η*L z)^2 :=
  upper_one_step (l.convex z) (l.lip z) (l.nonneg z) hη p x

end MomentLoss
end LastIterate.Scalar
