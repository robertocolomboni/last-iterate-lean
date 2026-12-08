module

public import LastIterate.Signs.RowRemoval

/-! # Countable dense detection of failure in arbitrary direction sets -/
public section
namespace LastIterate.Signs

open MeasureTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

variable {q m : ℕ}

/-- Continuity of the actual rowwise first absolute moment under L¹, with
the local dominating function (‖v‖+1) ‖x‖. -/
theorem continuous_projectionMass_id (μ : Measure (RowVector q)) (hi : Integrable id μ) :
    Continuous (projectionMass μ id) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply continuousAt_of_dominated (bound := fun x : RowVector q ↦ (‖v‖+1)*‖x‖)
  · exact Eventually.of_forall (fun w ↦ (continuous_abs.measurable.comp
      (innerSL ℝ w).continuous.measurable).aestronglyMeasurable)
  · have he : ∀ᶠ w in 𝓝 v, ‖w‖ < ‖v‖+1 :=
      continuous_norm.continuousAt.eventually_lt_const (by linarith)
    filter_upwards [he] with w hw
    filter_upwards with x
    simp only [id_eq, Real.norm_eq_abs, abs_abs]
    exact (abs_real_inner_le_norm w x).trans (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _))
  · exact hi.norm.const_mul _
  · exact Eventually.of_forall (fun x ↦ by fun_prop)

/-- The event of too few weak inequalities is open as a function of the
direction. We preserve every strictly failed constraint near that direction. -/
theorem isOpen_originalCount_lt (γ : ℝ) (μ : Fin m → Measure (RowVector q))
    (hi : ∀ i, Integrable id (μ i)) (x : Fin m → RowVector q) (t : ℝ) :
    IsOpen {v | originalCount γ μ x v < t} := by
  classical
  let S (i : Fin m) := {v | γ*projectionMass (μ i) id v ≤ ⟪v,x i⟫}
  have hS (i) : IsClosed (S i) := isClosed_le
    (continuous_const.mul (continuous_projectionMass_id _ (hi i))) (by fun_prop)
  let I (i : Fin m) (v : RowVector q) := if v ∈ S i then (1:ℝ) else 0
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hI (i : Fin m) : ∀ᶠ w in 𝓝 v, I i w ≤ I i v := by
    by_cases h : v ∈ S i
    · filter_upwards with w
      simp [I,h]
      split <;> norm_num
    · filter_upwards [(hS i).isOpen_compl.mem_nhds h] with w hw
      simp [I,h,show w ∉ S i from hw]
  filter_upwards [eventually_all.mpr hI] with w hw
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hw j)).trans_lt hv

/-- Pick one countable family once and for all inside the (not necessarily
measurable) deterministic direction set. It detects failure in every sample. -/
theorem countable_failure_directions (V : Set (RowVector q)) (γ : ℝ)
    (μ : Fin m → Measure (RowVector q)) (hi : ∀ i, Integrable id (μ i)) (t : ℝ) :
    ∃ D : Set V, D.Countable ∧ ∀ x,
      (∃ v ∈ V, originalCount γ μ x v < t) ↔ (∃ k : D, originalCount γ μ x k.val.val < t) := by
  obtain ⟨D,hD,hdense⟩ := TopologicalSpace.exists_countable_dense V
  refine ⟨D,hD,fun x ↦ ⟨?_,?_⟩⟩
  · rintro ⟨v,hv,hf⟩
    obtain ⟨w,hw,hwf⟩ := hdense.exists_mem_open
      ((isOpen_originalCount_lt γ μ hi x t).preimage continuous_subtype_val) ⟨⟨v,hv⟩,hf⟩
    exact ⟨⟨w,hw⟩,hwf⟩
  · rintro ⟨k,hk⟩
    exact ⟨_,k.val.property,hk⟩

end LastIterate.Signs
