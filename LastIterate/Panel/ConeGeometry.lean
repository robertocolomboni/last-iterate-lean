module
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Convex.Topology

/-! Geometric primitives for panel:minimax and panel:budget. -/
public section
namespace LastIterate.Panel
open Set Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem choose_common_chord {X Y : Set E} (hX : X.Nonempty) (cX : Convex ℝ X) (kX : IsCompact X)
    (hY : Y.Nonempty) (cY : Convex ℝ Y) (kY : IsCompact Y) {b : ℝ}
    (test : ∀ v ∈ Y, ∃ w ∈ X, ⟪v,w⟫ ≤ b) :
    ∃ w ∈ X, ∀ v ∈ Y, ⟪v,w⟫ ≤ b := by
  let f (w v : E) := ⟪v,w⟫
  obtain ⟨a,ha,c,hc,hac⟩ := Sion.exists_isSaddlePointOn (f:=f) hX cX kX
    (fun v _ ↦ (continuous_const.inner continuous_id).continuousOn.lowerSemicontinuousOn)
    (fun v _ ↦ ((innerSL ℝ v).toLinearMap.convexOn cX).quasiconvexOn)
    cY hY kY (fun w _ ↦ (continuous_id.inner continuous_const).continuousOn.upperSemicontinuousOn)
    (fun w _ ↦ by
      change QuasiconcaveOn ℝ Y (fun v ↦ ⟪v,w⟫)
      rw [show (fun v ↦ ⟪v,w⟫) = (innerSL ℝ w : E → ℝ) from funext (fun v ↦ real_inner_comm _ _)]
      exact ((innerSL ℝ w).toLinearMap.concaveOn cY).quasiconcaveOn)
  obtain ⟨w,hw,hwc⟩ := test c hc
  exact ⟨a,ha,fun v hv ↦ (hac w hw v hv).trans hwc⟩

variable [CompleteSpace E]

@[expose] noncomputable def coneProjection (C : PointedCone ℝ E) (hc : IsClosed (C : Set E)) (x : E) : E :=
  (exists_norm_eq_iInf_of_complete_convex (show (C : Set E).Nonempty from ⟨0,C.zero_mem⟩)
    hc.isComplete C.convex x).choose

theorem coneProjection_spec (C : PointedCone ℝ E) (hc : IsClosed (C : Set E)) (x : E) :
    coneProjection C hc x ∈ C ∧ ‖x-coneProjection C hc x‖ = ⨅ y : C, ‖x-(y:E)‖ :=
  (exists_norm_eq_iInf_of_complete_convex (show (C : Set E).Nonempty from ⟨0,C.zero_mem⟩)
    hc.isComplete C.convex x).choose_spec

theorem projection_variational (C : PointedCone ℝ E) (hc : IsClosed (C : Set E)) (x : E) :
    let p := coneProjection C hc x
    ⟪x-p,p⟫ = 0 ∧ ∀ w ∈ C, ⟪x-p,w⟫ ≤ 0 := by
  let p := coneProjection C hc x
  obtain ⟨hp,he⟩ := coneProjection_spec C hc x
  have h := (norm_eq_iInf_iff_real_inner_le_zero C.convex hp).mp he
  have h0 := h 0 C.zero_mem
  have h2 := h (p+p) (C.add_mem hp hp)
  rw [zero_sub,inner_neg_right] at h0
  rw [add_sub_cancel_right] at h2
  have eq : ⟪x-p,p⟫ = 0 := le_antisymm h2 (by linarith only [h0])
  refine ⟨eq,fun w hw ↦ ?_⟩
  have hh := h w hw
  change ⟪x-p,w-p⟫ ≤ 0 at hh
  rwa [inner_sub_right,eq,sub_zero] at hh

/-- Actual maximum over the cone unit ball, including the case of a
zero projection (then 0 is a maximizer). -/
theorem cone_projection_maximum (C : PointedCone ℝ E) (hc : IsClosed (C : Set E)) (x : E) :
    IsGreatest ((fun w ↦ ⟪w,x⟫) '' ((C : Set E) ∩ closedBall 0 1)) ‖coneProjection C hc x‖ := by
  let p := coneProjection C hc x
  obtain ⟨eq,hpol⟩ := projection_variational C hc x
  have hp := (coneProjection_spec C hc x).1
  have hin : ⟪p,x⟫ = ‖p‖^2 := by
    change ⟪x-p,p⟫ = 0 at eq
    rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm p x] at eq
    linarith only [eq]
  constructor
  · by_cases h : p = 0
    · exact ⟨0,⟨C.zero_mem,mem_closedBall_self (by norm_num)⟩,by change ⟪(0:E),x⟫ = ‖p‖; simp [h]⟩
    · have hn := norm_pos_iff.mpr h
      refine ⟨‖p‖⁻¹ • p,⟨C.smul_mem (inv_pos.mpr hn).le hp,?_⟩,?_⟩
      · simp [mem_closedBall,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,hn.ne']
      · change ⟪‖p‖⁻¹ • p,x⟫ = ‖p‖
        rw [real_inner_smul_left,hin]
        field_simp [hn.ne']
  · rintro _ ⟨w,⟨hw,hb⟩,rfl⟩
    have h := hpol w hw
    change ⟪x-p,w⟫ ≤ 0 at h
    rw [inner_sub_left] at h
    have hn : ‖w‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hb
    change ⟪w,x⟫ ≤ ‖p‖
    rw [real_inner_comm x w]
    calc ⟪x,w⟫ ≤ ⟪p,w⟫ := by linarith only [h]
         _ ≤ ‖p‖*‖w‖ := real_inner_le_norm _ _
         _ ≤ ‖p‖ := by nlinarith only [mul_le_mul_of_nonneg_left hn (norm_nonneg p)]

end LastIterate.Panel
