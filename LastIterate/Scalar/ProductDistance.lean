module

public import LastIterate.Scalar.ProductBounds
import Mathlib.Tactic.Linarith

/-! # Recover the comparator from the actual Euclidean infimum-distance premise -/
public section
namespace LastIterate.Scalar.Product
open Set Metric MeasureTheory Real Signs
open scoped BigOperators
variable {d : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
variable {I : Fin d → Set ℝ} {f : Fin d → ℝ → Z → ℝ} {L : Fin d → Z → ℝ} {g : Fin d → ℝ}

@[expose] def euclideanDomain (I : Fin d → Set ℝ) : Set (RowVector d) := {x | ∀ i,x i∈I i}
@[expose] def euclideanPoint (w : Box I) : RowVector d := WithLp.toLp 2 (ambient w)
@[expose] noncomputable def euclideanLoss (f : Fin d → ℝ → Z → ℝ) (v : RowVector d) := total f (WithLp.ofLp v)

theorem euclidean_closed (h : ∀ j,IsClosed (I j)) : IsClosed (euclideanDomain I) := by
  rw [show euclideanDomain I=⋂ j,(fun v : RowVector d ↦ v j) ⁻¹' I j by ext; simp [euclideanDomain]]
  exact isClosed_iInter (fun j ↦ (h j).preimage (PiLp.continuous_apply 2 _ j))

namespace UniformData
variable {r : Box I} (a : UniformData μ I f L g r)
include a

omit [IsProbabilityMeasure μ] in
theorem euclidean_population {G : ℝ} (hG : 0≤G) (hg : ∑ j,(g j)^2≤G^2) :
    PopulationLossOn (euclideanDomain I) μ (euclideanLoss f) G := by
  let back (v : euclideanDomain I) : Box I := fun j ↦ ⟨v.val j,v.2 j⟩
  have hb : Measurable back := Measurable.of_eval (fun j ↦
    (((PiLp.continuous_apply 2 _ j).measurable.comp measurable_subtype_coe).subtype_mk : Measurable (fun v ↦ back v j)))
  refine ⟨a.joint.comp ((hb.comp measurable_fst).prodMk measurable_snd),?_,?_,euclideanPoint r,fun j ↦ (r j).2,a.anchor⟩
  · intro z
    refine ⟨?_,?_⟩
    · intro x hx y hy s t hs ht hst j
      exact (a.intervals j) (hx j) (hy j) hs ht hst
    · intro x hx y hy s t hs ht hst
      change ∑ j,f j (s • x j+t • y j) z≤s*(∑ j,f j (x j) z)+t*(∑ j,f j (y j) z)
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _ ↦ (a.convex j z).2 (hx j) (hy j) hs ht hst)
  · intro x hx y hy z
    change |(∑ j,f j (x j) z)-(∑ j,f j (y j) z)|≤G*‖x-y‖
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j,g j*|x j-y j| := Finset.sum_le_sum (fun j _ ↦ by
        have hh := (a.lip j z).dist_le_mul _ (hx j) _ (hy j)
        simp only [Real.dist_eq,Real.coe_toNNReal _ (a.nonneg j z)] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (a.bound j z) (abs_nonneg _)))
      _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ g (fun j ↦ |x j-y j|)).trans (by
        simp only [sq_abs]
        rw [EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
        exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨hG,hg⟩) (sqrt_nonneg _))

/-- H and its risk-minimizer set live in the Hilbert product. Thus the
following conversion is from the exact original initial-distance hypothesis,
not a sup-norm replacement or an assumption of a preselected nearest point. -/
theorem nearest {G D : ℝ} (w : Box I) (hG : 0≤G) (hg : ∑ j,(g j)^2≤G^2)
    (hatt : ∃ u∈euclideanDomain I,IsMinOn (populationRisk μ (euclideanLoss f)) (euclideanDomain I) u)
    (hD : infDist (euclideanPoint w) (riskMinimizers (euclideanDomain I) μ (euclideanLoss f))≤D) :
    ∃ p : Box I, IsMinOn (populationRisk μ (total f)) (domain I) (ambient p) ∧
      ∑ j,((w j:ℝ)-p j)^2≤D^2 := by
  obtain ⟨u,hu,hd⟩ := (a.euclidean_population hG hg).exists_minimizer_dist_le hG (euclidean_closed a.closed) hatt hD
  let p : Box I := fun j ↦ ⟨u j,hu.1 j⟩
  refine ⟨p,?_,?_⟩
  · apply isMinOn_iff.mpr
    intro v hv
    let v' : RowVector d := WithLp.toLp 2 v
    change populationRisk μ (euclideanLoss f) u≤populationRisk μ (euclideanLoss f) v'
    rw [hu.2]
    exact sub_nonneg.mp (excessRisk_nonneg (H := euclideanDomain I) (x := v') hv hatt)
  · simpa only [EuclideanSpace.real_norm_sq_eq,euclideanPoint,PiLp.sub_apply,WithLp.ofLp_toLp,ambient,p] using
      pow_le_pow_left₀ (norm_nonneg _) hd 2

end UniformData
end LastIterate.Scalar.Product
