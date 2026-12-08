module
public import LastIterate.Panel.FiniteCone
public import Mathlib.Analysis.Convex.Combination

/-! Choosing one comparison chord before evaluating all older directions. -/
public section
namespace LastIterate.Panel
open Set Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scale_to_convex_hull {U : Set E} {v : E} (hv : v ∈ PointedCone.hull ℝ U) (hne : v ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∃ p ∈ convexHull ℝ U, k • p = v := by
  classical
  obtain ⟨c,hU,hc,hs⟩ := PointedCone.mem_hull_set.mp hv
  have hne' : c.support.Nonempty := by
    by_contra h
    rw [Finsupp.sum,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hs
    exact hne hs.symm
  have hk : 0 < ∑ i ∈ c.support, c i := Finset.sum_pos
    (fun i hi ↦ lt_of_le_of_ne (hc i) (Finsupp.mem_support_iff.mp hi).symm) hne'
  refine ⟨_,hk,c.support.centerMass c id,c.support.centerMass_mem_convexHull (fun i _ ↦ hc i) hk (fun i hi ↦ hU hi),?_⟩
  simpa only [Finset.centerMass,smul_inv_smul₀ hk.ne',id_eq,Finsupp.sum] using hs

/-- The manuscript's eta is nonnegative (in particular its declared
positive step size qualifies). No restriction on U, which may be empty. -/
theorem panel_minimax [FiniteDimensional ℝ E] [CompleteSpace E] (U S : Finset E)
    (hS : S.Nonempty) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ p ∈ convexHull ℝ (U:Set E), ∃ w ∈ S, ⟪p,w⟫ ≤ η*‖p‖) :
    ∃ w ∈ convexHull ℝ (S:Set E), ‖coneProjection (PointedCone.hull ℝ (U:Set E)) (positive_hull_closed U) w‖ ≤ η := by
  let C := PointedCone.hull ℝ (U:Set E)
  let X := convexHull ℝ (S:Set E)
  let Y := (C:Set E) ∩ closedBall (0:E) 1
  have h0 : (0:E) ∈ Y := ⟨C.zero_mem,mem_closedBall_self (by norm_num)⟩
  have hX : X.Nonempty := hS.to_set.mono (subset_convexHull ℝ _)
  have hY : IsCompact Y := (isCompact_closedBall (0:E) 1).inter_left (positive_hull_closed U)
  have test (v : E) (hv : v ∈ Y) : ∃ w ∈ X, ⟪v,w⟫ ≤ η := by
    by_cases hz : v = 0
    · obtain ⟨w,hw⟩ := hX
      exact ⟨w,hw,by simpa only [hz,inner_zero_left] using hη⟩
    obtain ⟨k,hk,p,hp,he⟩ := scale_to_convex_hull hv.1 hz
    obtain ⟨w,hw,hh⟩ := h p hp
    have hn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hv.2
    rw [← he,norm_smul,Real.norm_of_nonneg hk.le] at hn
    refine ⟨w,subset_convexHull ℝ _ hw,?_⟩
    rw [← he,real_inner_smul_left]
    nlinarith only [mul_le_mul_of_nonneg_left hh hk.le, mul_le_mul_of_nonneg_left hn hη]
  obtain ⟨w,hw,hall⟩ := choose_common_chord hX (convex_convexHull _ _) (S.finite_toSet.isCompact_convexHull ℝ)
    ⟨0,h0⟩ (C.convex.inter (convex_closedBall _ _)) hY test
  obtain ⟨v,hv,he⟩ := (cone_projection_maximum C (positive_hull_closed U) w).1
  exact ⟨w,hw,he ▸ hall v hv⟩

/-- Counterexample to reading the local statement with an arbitrary
real tolerance unrelated to the manuscript's positive eta. -/
theorem empty_hull_negative_tolerance {η : ℝ} (hη : η < 0) :
    (∀ p ∈ convexHull ℝ (∅ : Set ℝ), ∃ w ∈ ({0}:Finset ℝ), ⟪p,w⟫ ≤ η*‖p‖) ∧
    ¬ ∃ w ∈ convexHull ℝ ({0}:Set ℝ), ‖coneProjection (PointedCone.hull ℝ (∅:Set ℝ))
      (by simpa only [Finset.coe_empty] using positive_hull_closed (∅:Finset ℝ)) w‖ ≤ η := by
  constructor
  · simp
  · rintro ⟨w,_,hh⟩
    exact hη.not_ge ((norm_nonneg _).trans hh)

end LastIterate.Panel
