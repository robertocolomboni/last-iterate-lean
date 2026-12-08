module

public import LastIterate.Signs.RowPatterns
public import LastIterate.Signs.Win
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The uniform Euclidean unit ball used in the sharpness example -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set Metric
open scoped BigOperators RealInnerProductSpace ENNReal

/-- Normalized Lebesgue volume on the closed unit ball in `ℝ^q`. -/
@[expose] noncomputable def uniformUnitBall (q : ℕ) : Measure (RowVector q) :=
  ProbabilityTheory.cond volume (closedBall 0 1)

instance (q : ℕ) : IsProbabilityMeasure (uniformUnitBall q) :=
  cond_isProbabilityMeasure_of_finite (measure_closedBall_pos volume _ zero_lt_one).ne'
    measure_closedBall_lt_top.ne

variable {q : ℕ}

theorem uniformUnitBall_ae_norm_le : ∀ᵐ x ∂uniformUnitBall q, ‖x‖ ≤ 1 := by
  simpa [uniformUnitBall,mem_closedBall,dist_zero_right] using
    (ae_cond_mem (μ := (volume : Measure (RowVector q))) (s := closedBall 0 1) measurableSet_closedBall)

/-- Orthogonal transformations preserve the uniform probability, not just
ambient volume. -/
theorem uniformUnitBall_measurePreserving (L : RowVector q ≃ₗᵢ[ℝ] RowVector q) :
    MeasurePreserving L (uniformUnitBall q) (uniformUnitBall q) := by
  refine ⟨L.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply L.continuous.measurable hs]
  simp only [uniformUnitBall,cond_apply measurableSet_closedBall]
  have he : closedBall 0 1 ∩ L ⁻¹' s = L ⁻¹' (closedBall 0 1 ∩ s) := by
    ext x; simp [mem_closedBall,dist_zero_right]
  rw [he,L.measurePreserving.measure_preimage (measurableSet_closedBall.inter hs).nullMeasurableSet]

/-- Every open cap strictly below height one has positive probability. -/
theorem uniformUnitBall_cap_pos {v : RowVector q} (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1) :
    0 < uniformUnitBall q {x | a < ⟪v,x⟫} := by
  let A := {x : RowVector q | a < ⟪v,x⟫}
  have hA : IsOpen A := isOpen_lt continuous_const (innerSL ℝ v).continuous
  obtain ⟨d,hd,hd1⟩ := exists_between (max_lt ha zero_lt_one)
  have hd0 : 0 < d := (le_max_right _ _).trans_lt hd
  have hne : (ball 0 1 ∩ A).Nonempty := by
    refine ⟨d • v,?_,?_⟩
    · simpa [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hd0,hv] using hd1
    · simpa [A,real_inner_smul_right,real_inner_self_eq_norm_sq,hv] using (le_max_left _ _).trans_lt hd
  have hpos := (isOpen_ball.inter hA).measure_pos volume hne
  rw [uniformUnitBall,cond_apply measurableSet_closedBall]
  apply pos_iff_ne_zero.mpr
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr measure_closedBall_lt_top.ne)
    (hpos.trans_le (measure_mono (inter_subset_inter_left _ ball_subset_closedBall))).ne'

theorem uniformUnitBall_abs_inner_le {v : RowVector q} (hv : ‖v‖ = 1) :
    ∀ᵐ x ∂uniformUnitBall q, |⟪v,x⟫| ≤ 1 := by
  filter_upwards [uniformUnitBall_ae_norm_le (q := q)] with x hx
  simpa [hv] using (abs_real_inner_le_norm v x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg v))

/-- The exact manuscript normalization, for every unit direction. -/
theorem uniformUnitBall_projectionEssSup {v : RowVector q} (hv : ‖v‖ = 1) :
    projectionEssSup (uniformUnitBall q) v = 1 := by
  apply le_antisymm
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [uniformUnitBall_abs_inner_le hv] with x hx
    exact EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans hx)
  · by_contra! hh
    obtain ⟨a,ha,ha1⟩ := EReal.exists_between_coe_real hh
    have h1 : a < 1 := EReal.coe_lt_coe_iff.mp ha1
    have hle : ∀ᵐ x ∂uniformUnitBall q, ⟪v,x⟫ ≤ a := by
      filter_upwards [ae_le_essSup (μ := uniformUnitBall q) (f := fun x : RowVector q ↦ (⟪v,x⟫:EReal))] with x hx
      exact EReal.coe_le_coe_iff.mp (hx.trans ha.le)
    exact (uniformUnitBall_cap_pos hv h1).ne' (by simpa only [not_le] using ae_iff.mp hle)

theorem uniformUnitBall_projection_memLp {v : RowVector q} (hv : ‖v‖ = 1) (p : ℝ≥0∞) :
    MemLp (fun x ↦ ⟪v,x⟫) p (uniformUnitBall q) :=
  MemLp.of_bound (innerSL ℝ v).continuous.aestronglyMeasurable 1 (uniformUnitBall_abs_inner_le hv)

theorem uniformUnitBall_projection_centered (v : RowVector q) :
    ∫ x, ⟪v,x⟫ ∂uniformUnitBall q = 0 := by
  let L := (ℝ ∙ (v - -v))ᗮ.reflection
  have hLv : L v = -v := Submodule.reflection_sub (norm_neg _).symm
  have hneg (x : RowVector q) : ⟪v,L x⟫ = -⟪v,x⟫ := by
    have h := L.inner_map_map v x
    rw [hLv,inner_neg_left] at h
    linarith
  have h := (uniformUnitBall_measurePreserving L).hasLaw.integral_comp (innerSL ℝ v).continuous.aestronglyMeasurable
  change (∫ x, ⟪v,L x⟫ ∂uniformUnitBall q) = ∫ x, ⟪v,x⟫ ∂uniformUnitBall q at h
  simp_rw [hneg] at h
  rw [integral_neg] at h
  linarith

theorem uniformUnitBall_projection_variance_pos {v : RowVector q} (hv : ‖v‖ = 1) :
    0 < Var[fun x ↦ ⟪v,x⟫; uniformUnitBall q] := by
  refine (variance_nonneg _ _).lt_of_ne' ?_
  intro hh
  have h := ae_eq_integral_of_variance_eq_zero (uniformUnitBall_projection_memLp hv 2) hh
  rw [uniformUnitBall_projection_centered] at h
  have hl : ∀ᵐ x ∂uniformUnitBall q, ⟪v,x⟫ ≤ 0 := h.mono fun _ hx ↦ hx.le
  exact (uniformUnitBall_cap_pos hv zero_lt_one).ne' (by simpa only [not_le] using ae_iff.mp hl)

end LastIterate.Signs
