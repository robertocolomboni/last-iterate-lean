module

public import LastIterate.Signs.RowPatterns
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Measurably selecting a common orthogonal unit direction -/
public section
namespace LastIterate.Signs

open MeasureTheory Set Submodule Module InnerProductSpace
open scoped RealInnerProductSpace BigOperators

variable {q d : ℕ}

/-- Gram–Schmidt is Borel in its input vectors even where a rank drops:
the zero denominator in the line projection is interpreted as zero. -/
theorem measurable_gramSchmidt {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → RowVector q} (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    Measurable (fun ω ↦ gramSchmidt ℝ (fun i ↦ f i ω) n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    simp_rw [gramSchmidt_def ℝ _ n, Submodule.starProjection_singleton]
    apply (hf n).sub
    apply Finset.measurable_fun_sum
    intro i hi
    have hg : Measurable (fun ω ↦ gramSchmidt ℝ (fun j ↦ f j ω) i) := ih i (Finset.mem_Iio.mp hi)
    exact ((hg.inner (𝕜 := ℝ) (hf n)).div (hg.norm.pow_const 2)).smul hg

@[expose] def appendCoordinate (y : Fin d → RowVector q) (x : RowVector q) (i : ℕ) :=
  if hi : i < d then y ⟨i,hi⟩ else x

/-- Residual of `x` after its orthogonal projection onto the supplied span
is removed, including linearly dependent input rows. -/
@[expose] noncomputable def orthogonalResidual (y : Fin d → RowVector q) (x : RowVector q) :=
  gramSchmidt ℝ (appendCoordinate y x) d

theorem measurable_orthogonalResidual (x : RowVector q) :
    Measurable (fun y : Fin d → RowVector q ↦ orthogonalResidual y x) := by
  apply measurable_gramSchmidt
  intro i
  by_cases hi : i < d
  · simpa [appendCoordinate,hi] using (measurable_pi_apply (a := ⟨i,hi⟩) (X := fun _ : Fin d ↦ RowVector q))
  · simp [appendCoordinate,hi,measurable_const]

theorem orthogonalResidual_inner (y : Fin d → RowVector q) (x : RowVector q) (i : Fin d) :
    ⟪orthogonalResidual y x, y i⟫ = 0 := by
  simpa [orthogonalResidual,appendCoordinate,i.isLt] using
    gramSchmidt_inv_triangular ℝ (appendCoordinate y x) i.isLt

theorem mem_span_of_orthogonalResidual_eq_zero {y : Fin d → RowVector q} {x : RowVector q}
    (hz : orthogonalResidual y x = 0) : x ∈ span ℝ (range y) := by
  let f := appendCoordinate y x
  have he : f '' Set.Iio d = range y := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩; exact ⟨⟨a,ha⟩,by simp [f,appendCoordinate,Set.mem_Iio.mp ha]⟩
    · rintro ⟨i,rfl⟩; exact ⟨i,i.isLt,by simp [f,appendCoordinate]⟩
  have hf : f d = x := by simp [f,appendCoordinate]
  change gramSchmidt ℝ f d = 0 at hz
  rw [← he,← span_gramSchmidt_Iio ℝ f d,← hf,gramSchmidt_def' ℝ f d,hz,zero_add]
  apply Submodule.sum_mem
  intro i hi
  rw [Submodule.starProjection_singleton]
  exact Submodule.smul_mem _ _ (subset_span ⟨i,Finset.mem_Iio.mp hi,rfl⟩)

/-- The exact first-nonzero-coordinate construction mentioned in the paper.
Search the standard coordinate vectors in index order, then normalize the
first nonzero orthogonal residual. -/
theorem exists_measurable_orthogonal_unit (hd : d < q) :
    ∃ u : (Fin d → RowVector q) → RowVector q, Measurable u ∧
      (∀ y, ‖u y‖ = 1) ∧ ∀ y i, ⟪u y,y i⟫ = 0 := by
  classical
  let b := (EuclideanSpace.basisFun (Fin q) ℝ).toBasis
  let e (n : ℕ) : RowVector q := if hn : n<q then b ⟨n,hn⟩ else 0
  let g (n : ℕ) (y : Fin d → RowVector q) := orthogonalResidual y (e n)
  have hg n : Measurable (g n) := measurable_orthogonalResidual _
  have hex (y : Fin d → RowVector q) : ∃ n, g n y ≠ 0 := by
    by_contra! hh
    have hle : span ℝ (range b) ≤ span ℝ (range y) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply mem_span_of_orthogonalResidual_eq_zero
      simpa [g,e,i.isLt] using hh i.val
    rw [b.span_eq] at hle
    have hdim := finrank_le_of_span_eq_top (top_unique hle)
    simpa using (show ¬ finrank ℝ (RowVector q) ≤ Fintype.card (Fin d) by simpa using hd.not_ge) hdim
  let z (y : Fin d → RowVector q) := g (Nat.find (hex y)) y
  have hmeas : Measurable z := Measurable.find hg (fun n ↦ (measurableSet_eq_fun (hg n) measurable_const).compl) hex
  refine ⟨fun y ↦ NormedSpace.normalize (z y), ?_, (fun y ↦ NormedSpace.norm_normalize (Nat.find_spec (hex y))), ?_⟩
  · exact hmeas.norm.inv.smul hmeas
  · intro y i
    simp [NormedSpace.normalize,z,g,real_inner_smul_left,orthogonalResidual_inner]

end LastIterate.Signs
