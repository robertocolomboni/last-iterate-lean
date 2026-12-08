module

public import LastIterate.Signs.Complete
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # A jointly measurable sign event for history-dependent score laws

The scalar loss itself need not be bounded. This module applies to bounded
*differences* of losses and supporting slopes; their essential support is
continuous in the testing direction, so one countable dense test suffices.
-/
public section
namespace LastIterate.Panel

open MeasureTheory ProbabilityTheory Filter Set LastIterate.Signs
open scoped RealInnerProductSpace BigOperators Topology

variable {q r : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

/-- Real essential support of a uniformly bounded score. This is used only
after the exact common-loss offset has been canceled. -/
@[expose] noncomputable def scoreCap (μ : Measure Z) (Y : Z → RowVector q) (v : RowVector q) : ℝ :=
  essSup (fun z ↦ ⟪v,Y z⟫) μ

theorem scoreCap_iff_ae_le {Y : Z → RowVector q} {B : ℝ} (hB : ∀ z, ‖Y z‖ ≤ B)
    (v : RowVector q) (a : ℝ) : scoreCap μ Y v ≤ a ↔ ∀ᵐ z ∂μ, ⟪v,Y z⟫ ≤ a := by
  have h (z) : |⟪v,Y z⟫| ≤ ‖v‖*B := (abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _))
  have hsup : (ae μ).IsBoundedUnder (· ≤ ·) (fun z ↦ ⟪v,Y z⟫) :=
    ⟨_,show ∀ᵐ z ∂μ, ⟪v,Y z⟫ ≤ ‖v‖*B from .of_forall fun z ↦ (abs_le.mp (h z)).2⟩
  have hinf := isCoboundedUnder_le_of_le (ae μ) (fun z ↦ (abs_le.mp (h z)).1)
  exact ⟨fun hle ↦ (ae_le_essSup hsup).mono fun _ hx ↦ hx.trans hle, fun hle ↦ essSup_le_of_ae_le a hle hinf⟩

theorem scoreCap_diff_le {Y : Z → RowVector q} {B : ℝ} (hB : ∀ z, ‖Y z‖ ≤ B) (v w : RowVector q) :
    scoreCap μ Y v - scoreCap μ Y w ≤ ‖v-w‖*B := by
  apply sub_le_iff_le_add.mpr
  apply (scoreCap_iff_ae_le hB v _).mpr
  filter_upwards [(scoreCap_iff_ae_le hB w (scoreCap μ Y w)).mp le_rfl] with z hz
  have hh := (real_inner_le_norm (v-w) (Y z)).trans (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _))
  rw [inner_sub_left] at hh
  linarith

theorem continuous_scoreCap {Y : Z → RowVector q} {B : ℝ} (hB : ∀ z, ‖Y z‖ ≤ B) :
    Continuous (scoreCap μ Y) := by
  obtain ⟨z,hz⟩ := (show ∀ᵐ z ∂μ, ‖Y z‖ ≤ B from .of_forall hB).exists
  have hpos : 0 ≤ B := (norm_nonneg (Y z)).trans hz
  exact (show LipschitzWith B.toNNReal (scoreCap μ Y) from lipschitzWith_iff_dist_le_mul.mpr fun v w ↦ by
    rw [Real.toNNReal_of_nonneg hpos,Real.dist_eq,dist_eq_norm,mul_comm]
    change |scoreCap μ Y v-scoreCap μ Y w| ≤ ‖v-w‖*B
    apply abs_le.mpr
    exact ⟨by have h := scoreCap_diff_le (μ := μ) hB w v; rw [norm_sub_rev] at h; linarith,
      scoreCap_diff_le hB v w⟩).continuous

theorem measurable_scoreCap {A : Type*} [MeasurableSpace A] {Y : A → Z → RowVector q}
    (hY : Measurable (Function.uncurry Y)) (hB : ∀ a, ∃ B : ℝ, ∀ z, ‖Y a z‖ ≤ B)
    (v : RowVector q) : Measurable (fun a ↦ scoreCap μ (Y a) v) := by
  apply measurable_of_Iic
  intro b
  let D := {p : A × Z | b < ⟪v,Y p.1 p.2⟫}
  have hm : MeasurableSet D := measurableSet_lt measurable_const ((innerSL ℝ v).continuous.measurable.comp hY)
  have he : (fun a ↦ scoreCap μ (Y a) v) ⁻¹' Iic b = {a | μ (Prod.mk a ⁻¹' D) = 0} := by
    ext a
    obtain ⟨B,h⟩ := hB a
    change scoreCap μ (Y a) v ≤ b ↔ _
    rw [scoreCap_iff_ae_le h v b,ae_iff]
    simp [D]
  rw [he]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left hm) measurable_const

/-- The original sign theorem threshold is at most the finite real cap;
using its weak success inequality therefore gives the real cap as well. -/
theorem projectionEssSup_le_scoreCap {Y : Z → RowVector q} (hY : Measurable Y)
    {B : ℝ} (hB : ∀ z, ‖Y z‖ ≤ B) (v : RowVector q) :
    projectionEssSup (μ.map Y) v ≤ (scoreCap μ Y v : EReal) := by
  refine essSup_le_of_ae_le _ ?_
  have h : ∀ᵐ y ∂μ.map Y, ⟪v,y⟫ ≤ scoreCap μ Y v :=
    (ae_map_iff hY.aemeasurable (measurableSet_le (innerSL ℝ v).continuous.measurable measurable_const)).mpr
      ((scoreCap_iff_ae_le hB v _).mp le_rfl)
  exact h.mono fun _ hh ↦ EReal.coe_le_coe_iff.mpr hh

end LastIterate.Panel
