module
public import LastIterate.Dimension.Coefficients
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! The Gram matrix in (50)–(52) of the cited v3 paper. Gershgorin applied
to the whole real symmetric matrix gives its strict positivity: the lower
triangular cross block has both row and column mass <=10/27. -/
public section
namespace LastIterate.Dimension
open Matrix Set Real
open scoped BigOperators
noncomputable section

abbrev Index (k : ℕ) := Fin k ⊕ Fin k
@[expose] def cross {k : ℕ} (i j : Fin k) : ℝ := if j ≤ i then -rootEps j else 0
@[expose] def block {k : ℕ} (i j : Fin k) : ℝ :=
  if i < j then -2*decay (j.val-i.val) else if j < i then -2*decay (i.val-j.val) else 1
@[expose] def gram (k : ℕ) : Matrix (Index k) (Index k) ℝ
  | .inl i,.inl j => if i=j then 1-3*eps i else 0
  | .inl i,.inr j => cross i j
  | .inr i,.inl j => cross j i
  | .inr i,.inr j => block i j

theorem block_symm {k : ℕ} (i j : Fin k) : block i j=block j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [block,h,not_lt.mpr h.le]
  · rfl
  · simp [block,h,not_lt.mpr h.le]

theorem gram_hermitian (k : ℕ) : (gram k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i=j
      · subst j; rfl
      · simp [gram,h,Ne.symm h]
    | inr j => rfl
  | inr i =>
    cases j with
    | inl j => rfl
    | inr j => exact block_symm j i

theorem cross_row {k : ℕ} (i : Fin k) : (∑ j,‖cross i j‖)≤10/27 := by
  have h := decay_sum (Finset.univ : Finset (Fin k)) (fun j ↦ j.rev.val)
    (fun a _ b _ hab ↦ Fin.rev_injective (Fin.ext hab))
  have hs (j : Fin k) : ‖cross i j‖≤decay j.rev.val/3 := by
    by_cases hj : j ≤ i
    · simpa [cross,hj,abs_of_pos (rootEps_pos j)] using rootEps_le j
    · simpa only [cross,ite_eq_right hj,norm_zero] using div_nonneg (decay_pos j.rev.val).le (show (0:ℝ)≤3 by norm_num)
  refine (Finset.sum_le_sum (fun j _ ↦ hs j)).trans ?_
  rw [← Finset.sum_div]
  linarith only [h]

theorem cross_col {k : ℕ} (i : Fin k) : (∑ j,‖cross j i‖)≤10/27 := by
  let s := (Finset.univ : Finset (Fin k)).filter (fun j ↦ i≤j)
  have hh : ∀ j∈s, i≤j := fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hf : Set.InjOn (fun j : Fin k ↦ j.val-i.val) s := by
    intro a ha b hb hab
    change a.val-i.val=b.val-i.val at hab
    exact Fin.ext (by have := hh a ha; have := hh b hb; omega)
  have h := decay_sum s _ hf
  have he : (∑ j,‖cross j i‖)=∑ j ∈ s, rootEps i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : i≤j <;> simp [cross,hj,abs_of_pos (rootEps_pos i)]
  rw [he]
  refine (Finset.sum_le_sum (fun j _ ↦ (rootEps_le i).trans (div_le_div_of_nonneg_right
    (decay_anti (show j.val-i.val ≤ i.rev.val by simp only [Fin.val_rev]; omega)) (by norm_num)))).trans ?_
  rw [← Finset.sum_div]
  linarith only [h]

theorem block_row {k : ℕ} (i : Fin k) :
    (∑ j, if i=j then 0 else ‖block i j‖)≤4/9 := by
  let lo := (Finset.univ : Finset (Fin k)).filter (fun j ↦ j < i)
  let hi := (Finset.univ : Finset (Fin k)).filter (fun j ↦ i<j)
  have hlo : ∀ j∈lo,j.val < i.val := fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hhi : ∀ j∈hi,i.val<j.val := fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hl := decay_sum_pos lo (fun j ↦ i.val-j.val) (fun a ha b hb hab ↦ Fin.ext (by
    change i.val-a.val=i.val-b.val at hab; have := hlo a ha; have := hlo b hb; omega))
    (fun a ha ↦ Nat.sub_pos_of_lt (hlo a ha))
  have hr := decay_sum_pos hi (fun j ↦ j.val-i.val) (fun a ha b hb hab ↦ Fin.ext (by
    change a.val-i.val=b.val-i.val at hab; have := hhi a ha; have := hhi b hb; omega))
    (fun a ha ↦ Nat.sub_pos_of_lt (hhi a ha))
  have hid : (∑ j, if i=j then 0 else ‖block i j‖)=2*((∑ j ∈ lo,decay (i.val-j.val))+
      ∑ j ∈ hi,decay (j.val-i.val)) := by
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hj|rfl|hj
    · simp [block,hj,hj.ne,not_lt.mpr hj.le,abs_of_pos (decay_pos _)]
    · simp
    · simp [block,hj,hj.ne',not_lt.mpr hj.le,abs_of_pos (decay_pos _)]
  rw [hid]
  linarith only [hl,hr]

theorem strict_rows (k : ℕ) (i : Index k) :
    (∑ j ∈ Finset.univ.erase i,‖gram k i j‖)<gram k i i := by
  have he : (∑ j ∈ Finset.univ.erase i,‖gram k i j‖)=∑ j,if i=j then 0 else ‖gram k i j‖ := by
    rw [← Finset.sum_erase_add (s := Finset.univ) _ (Finset.mem_univ i)]
    simp only [ite_true,add_zero]
    exact Finset.sum_congr rfl (fun j hj ↦ (ite_eq_right (Finset.ne_of_mem_erase hj).symm).symm)
  rw [he,Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp only [Sum.inl.injEq,Sum.inl_ne_inr,ite_false,gram,ite_true]
    have hzero (j : Fin k) : (if i=j then 0 else ‖if i=j then 1-3*eps i else 0‖)=0 := by split <;> simp_all
    simp only [hzero,Finset.sum_const_zero,zero_add]
    linarith only [cross_row i,eps_le i]
  | inr i =>
    simp only [Sum.inr_ne_inl,ite_false,Sum.inr.injEq,gram,block,lt_irrefl,ite_false]
    have h := block_row i
    unfold block at h
    linarith only [h,cross_col i]

theorem gram_posDef (k : ℕ) : (gram k).PosDef := by
  apply (gram_hermitian k).posDef_iff_eigenvalues_pos.mpr
  intro i
  have hs := (gram_hermitian k).eigenvalues_mem_spectrum_real i
  rw [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum] at hs
  obtain ⟨j,hj⟩ := eigenvalue_mem_ball hs
  rw [Metric.mem_closedBall,Real.dist_eq] at hj
  linarith only [(abs_le.mp hj).1,strict_rows k j]

end
end LastIterate.Dimension
