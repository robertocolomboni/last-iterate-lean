module
public import LastIterate.Panel.FiniteCone
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Charging one newly added ray to the squared distances from the two
signs of each orthonormal coordinate, as in panel:budget. -/
public section
namespace LastIterate.Panel
open Set Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {C D : PointedCone ℝ E}

theorem cone_projection_distance (hc :IsClosed (C:Set E)) (x : E) :
    infDist x (C:Set E) = ‖x-coneProjection C hc x‖ := by
  simp only [infDist_eq_iInf,dist_eq_norm]
  exact (coneProjection_spec C hc x).2.symm

theorem cone_projection_le_norm (hc : IsClosed (C:Set E)) (x : E) : ‖coneProjection C hc x‖ ≤ ‖x‖ := by
  obtain ⟨v,⟨_,hv⟩,he⟩ := (cone_projection_maximum C hc x).1
  have hn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hv
  rw [← he]
  exact (real_inner_le_norm v x).trans (by nlinarith only [mul_le_mul_of_nonneg_right hn (norm_nonneg x)])

theorem cone_dist_mono (hc : IsClosed (C:Set E)) (hCD : C ≤ D) (s : E) :
    infDist s (D:Set E)^2 ≤ infDist s (C:Set E)^2 := by
  have h := infDist_le_dist_of_mem (x:=s) (s:=(D:Set E)) (hCD (coneProjection_spec C hc s).1)
  rw [dist_eq_norm,← cone_projection_distance] at h
  exact pow_le_pow_left₀ infDist_nonneg h _

theorem signed_point_gain (hc : IsClosed (C:Set E)) (hCD : C ≤ D) {u s : E} {b : ℝ}
    (hu : u ∈ D) (hun : ‖u‖ = 1) (hs : ‖s‖ ≤ 1) (ha : 0 ≤ ⟪s,u⟫) (hpr : ‖coneProjection C hc u‖ ≤ b) :
    ⟪s,u⟫^2 - 2*b*⟪s,u⟫ ≤ infDist s (C:Set E)^2 - infDist s (D:Set E)^2 := by
  let a := ⟪s,u⟫
  let p := coneProjection C hc s
  have hp : p ∈ C := (coneProjection_spec C hc s).1
  have hn : ‖p‖ ≤ 1 := (cone_projection_le_norm hc s).trans hs
  have hpu : ⟪p,u⟫ ≤ b := ((cone_projection_maximum C hc u).2
    (mem_image_of_mem _ (show p ∈ (C:Set E) ∩ closedBall (0:E) 1 from
      ⟨hp,by simpa only [mem_closedBall,dist_zero_right] using hn⟩))).trans hpr
  have hd := infDist_le_dist_of_mem (x:=s) (s:=(D:Set E)) (D.add_mem (hCD hp) (D.smul_mem ha hu))
  rw [dist_eq_norm,← sub_sub] at hd
  have hsq := pow_le_pow_left₀ infDist_nonneg hd 2
  rw [norm_sub_sq_real,real_inner_smul_right,inner_sub_left,norm_smul,Real.norm_of_nonneg ha,hun,mul_one] at hsq
  rw [cone_projection_distance hc]
  change a^2-2*b*a ≤ ‖s-p‖^2-_
  nlinarith only [hsq,mul_le_mul_of_nonneg_right hpu ha]

@[expose] noncomputable def pairDistance (s : E) (C : PointedCone ℝ E) :=
  infDist s (C:Set E)^2 + infDist (-s) (C:Set E)^2

theorem pairDistance_gain (hc : IsClosed (C:Set E)) (hCD : C ≤ D) {u e : E} {b : ℝ}
    (hu : u ∈ D) (hun : ‖u‖ = 1) (he : ‖e‖ ≤ 1) (hpr : ‖coneProjection C hc u‖ ≤ b) :
    |⟪e,u⟫|^2-2*b*|⟪e,u⟫| ≤ pairDistance e C - pairDistance e D := by
  rcases le_or_gt 0 ⟪e,u⟫ with ha|ha
  · rw [abs_of_nonneg ha]
    have h₁ := signed_point_gain hc hCD hu hun he ha hpr
    have h₂ := cone_dist_mono hc hCD (-e)
    dsimp only [pairDistance]
    linarith only [h₁,h₂]
  · have he' : ‖-e‖ ≤ 1 := by simpa only [norm_neg] using he
    have ha' : 0 ≤ ⟪-e,u⟫ := by rw [inner_neg_left]; linarith
    have h₁ := signed_point_gain hc hCD hu hun he' ha' hpr
    rw [inner_neg_left] at h₁
    rw [abs_of_neg ha]
    dsimp only [pairDistance]
    linarith only [h₁,cone_dist_mono hc hCD e]

end LastIterate.Panel
