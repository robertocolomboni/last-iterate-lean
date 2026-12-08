module

public import LastIterate.Signs.SharpDirection
public import LastIterate.Signs.DateSamples
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Independence and common projections for the later date increments -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {q d : ℕ} {X : ℕ → Ω → RowVector q}

/-- Increments after the first selected date admit a measurably chosen
common orthogonal unit direction, independent of the first prefix. Hence all
`d+1` selected prefix sums have exactly the same projection on it. -/
theorem independent_future_orthogonal_unit (hI : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hd : d < q) (k : ℕ → ℕ) (hk : Monotone k) :
    ∃ U : Ω → RowVector q, AEMeasurable U P ∧ (∀ ω, ‖U ω‖ = 1) ∧
      IndepFun U (prefixValue X (k 0)) P ∧
      ∀ ω i, i ≤ d → ⟪U ω,prefixValue X (k i) ω⟫ = ⟪U ω,prefixValue X (k 0) ω⟫ := by
  classical
  let S := Finset.range (k 0)
  let T := Finset.Ico (k 0) (k d)
  let I (i : Fin d) := Finset.Ico (k i) (k (i.val+1))
  have hsub (i : Fin d) : I i ⊆ T := by
    intro j hj
    exact Finset.mem_Ico.mpr ⟨(hk (Nat.zero_le _)).trans (Finset.mem_Ico.mp hj).1,
      (Finset.mem_Ico.mp hj).2.trans_le (hk i.isLt)⟩
  have hdis : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro j hj hsj
    exact (Finset.mem_range.mp hsj).not_ge (Finset.mem_Ico.mp hj).1
  let A (ω : Ω) (j : T) := X j ω
  let G (ω : Ω) (j : S) := X j ω
  let extend {M : Finset ℕ} (z : M → RowVector q) (a : ℕ) := if h : a ∈ M then z ⟨a,h⟩ else 0
  have hmext {M : Finset ℕ} (a : ℕ) : Measurable (fun z : M → RowVector q ↦ extend z a) := by
    by_cases ha : a∈M
    · simpa [extend,ha] using (measurable_pi_apply (X := fun _ : M ↦ RowVector q) ⟨a,ha⟩)
    · simp [extend,ha,measurable_const]
  let B (z : T → RowVector q) (i : Fin d) := ∑ j ∈ I i, extend z j
  let H (z : S → RowVector q) := ∑ j ∈ S, extend z j
  have hB : Measurable B := measurable_pi_iff.mpr (fun i ↦ Finset.measurable_fun_sum _ (fun j _ ↦ hmext j))
  have hH : Measurable H := Finset.measurable_fun_sum _ (fun j _ ↦ hmext j)
  have hHG : H ∘ G = prefixValue X (k 0) := by
    funext ω
    apply Finset.sum_congr rfl
    intro j hj
    simp [extend,G,hj]
  have hBi (ω : Ω) (i : Fin d) : B (A ω) i = prefixValue X (k (i.val+1)) ω - prefixValue X (k i) ω := by
    rw [show prefixValue X (k (i.val+1)) ω - prefixValue X (k i) ω = ∑ j ∈ I i, X j ω from
      (Finset.sum_Ico_eq_sub _ (hk (Nat.le_succ _))).symm]
    apply Finset.sum_congr rfl
    intro j hj
    simp [extend,A,hsub i hj]
  obtain ⟨u,hm,hu,ho⟩ := exists_measurable_orthogonal_unit hd
  let U := u ∘ B ∘ A
  have hA : AEMeasurable A P := aemeasurable_pi_iff.mpr (fun j ↦ hX j)
  have hag : IndepFun A G P := hI.indepFun_finset₀ T S hdis hX
  refine ⟨U,hm.comp_aemeasurable (hB.comp_aemeasurable hA), fun ω ↦ hu _, ?_, ?_⟩
  · rw [← hHG]
    exact hag.comp (hm.comp hB) hH
  · intro ω i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hh := ho (B (A ω)) ⟨i,hi⟩
      rw [hBi,inner_sub_right] at hh
      exact (sub_eq_zero.mp hh).trans (ih (Nat.le_of_succ_le hi))

end LastIterate.Signs
