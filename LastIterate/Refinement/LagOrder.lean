module
public import LastIterate.Refinement.IntervalGaps
public import Mathlib.Data.Finset.Sort
/-! Exact chronological reindexing of the *realized* set of positive lag
values, including gaps between intervals. No measurability of the final
rank is used for any martingale cancellation. -/
public section
namespace LastIterate.Refinement
open Finset Real
open scoped BigOperators RealInnerProductSpace Classical

@[expose] noncomputable def lagAt (S : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i<S.card then (S.orderIsoOfFin rfl (Fin.rev ⟨i,h⟩)).val else 0
@[expose] noncomputable def lagIndex (S : Finset ℕ) (N : ℕ) : ℕ :=
  if h : N∈S then Fin.val (Fin.rev ((S.orderIsoOfFin rfl).symm ⟨N,h⟩)) else S.card

theorem lagAt_mem (S : Finset ℕ) {i : ℕ} (hi : i<S.card) : lagAt S i∈S := by
  rw [lagAt,dite_eq_left hi]; exact Subtype.prop _
theorem lagIndex_lt (S : Finset ℕ) {N : ℕ} (hn : N∈S) : lagIndex S N<S.card := by
  rw [lagIndex,dite_eq_left hn]; exact Fin.isLt _
theorem lagAt_index (S : Finset ℕ) {N : ℕ} (hn : N∈S) : lagAt S (lagIndex S N)=N := by
  simp only [lagAt,lagIndex,dite_eq_left hn,dite_eq_left (Fin.isLt _)]
  change ((S.orderIsoOfFin rfl) (Fin.rev (Fin.rev ((S.orderIsoOfFin rfl).symm ⟨N,hn⟩)))).val=N
  rw [Fin.rev_rev,OrderIso.apply_symm_apply]
theorem lagIndex_at (S : Finset ℕ) {i : ℕ} (hi : i<S.card) : lagIndex S (lagAt S i)=i := by
  rw [lagIndex,dite_eq_left (lagAt_mem S hi)]
  simp only [lagAt,dite_eq_left hi]
  change (Fin.rev ((S.orderIsoOfFin rfl).symm ((S.orderIsoOfFin rfl) (Fin.rev ⟨i,hi⟩)))).val=i
  rw [OrderIso.symm_apply_apply,Fin.rev_rev]
theorem lagAt_inj (S : Finset ℕ) : Set.InjOn (lagAt S) (range S.card) := by
  intro i hi j hj he
  rw [← lagIndex_at S (mem_range.mp hi),← lagIndex_at S (mem_range.mp hj),he]
theorem lagAt_reverse (S : Finset ℕ) {i j : ℕ} (hi : i<S.card) (hj : j<S.card) :
    lagAt S j<lagAt S i ↔ i<j := by
  simp only [lagAt,dite_eq_left hi,dite_eq_left hj]
  change (S.orderIsoOfFin rfl) (Fin.rev ⟨j,hj⟩)<(S.orderIsoOfFin rfl) (Fin.rev ⟨i,hi⟩) ↔ _
  rw [OrderIso.lt_iff_lt]; simp [Fin.lt_def,Fin.rev]; omega
theorem lagAt_image (S : Finset ℕ) : (range S.card).image (lagAt S)=S := by
  ext N; constructor
  · intro h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact lagAt_mem S (mem_range.mp hi)
  · intro h; exact mem_image.mpr ⟨lagIndex S N,mem_range.mpr (lagIndex_lt S h),lagAt_index S h⟩

theorem lagAt_prefix (S : Finset ℕ) {i : ℕ} (hi : i<S.card) :
    (range i).image (lagAt S)=S.filter (fun M ↦ lagAt S i<M) := by
  ext M; constructor
  · intro h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hji := mem_range.mp hj
    exact mem_filter.mpr ⟨lagAt_mem S (hji.trans hi),(lagAt_reverse S (hji.trans hi) hi).mpr hji⟩
  · intro h; obtain ⟨hM,hlt⟩ := mem_filter.mp h
    have hlt' := (lagAt_reverse S (lagIndex_lt S hM) hi).mp (by simpa [lagAt_index S hM] using hlt)
    exact mem_image.mpr ⟨_,mem_range.mpr hlt',lagAt_index S hM⟩

theorem lagIndex_next (S : Finset ℕ) {M N : ℕ} (hM : M∈S) (hN : N∈S) (hNM : N<M)
    (hbetween : ∀ T∈S,N<T → T<M → False) : lagIndex S N=lagIndex S M+1 := by
  let i := lagIndex S M; let j := lagIndex S N
  have hi : i<S.card := lagIndex_lt S hM
  have hj : j<S.card := lagIndex_lt S hN
  have hei : lagAt S i=M := lagAt_index S hM
  have hej : lagAt S j=N := lagAt_index S hN
  have hij : i<j := (lagAt_reverse S hi hj).mp (by rwa [hei,hej])
  by_contra H
  change j≠i+1 at H
  have h' : i+1<j := by omega
  have hmid := lagAt_mem S (h'.trans hj)
  exact hbetween _ hmid (by rw [← hej]; exact (lagAt_reverse S (h'.trans hj) hj).mpr h')
    (by rw [← hei]; exact (lagAt_reverse S hi (h'.trans hj)).mpr (Nat.lt_succ_self i))

theorem lagAt_sum (S : Finset ℕ) (f : ℕ → ℝ) : (∑ i∈range S.card,f (lagAt S i))=∑ N∈S,f N := by
  calc
    _ = ∑ N∈(range S.card).image (lagAt S),f N := (sum_image (lagAt_inj S)).symm
    _ = _ := by rw [lagAt_image]
theorem lagAt_prefix_sum (S : Finset ℕ) {i : ℕ} (hi : i<S.card) (f : ℕ → ℝ) :
    (∑ j∈range i,f (lagAt S j))=∑ M∈S.filter (fun M ↦ lagAt S i<M),f M := by
  calc
    _ = ∑ M∈(range i).image (lagAt S),f M := (sum_image (fun a ha b hb ↦ @lagAt_inj S a
      (mem_range.mpr ((mem_range.mp ha).trans hi)) b (mem_range.mpr ((mem_range.mp hb).trans hi)))).symm
    _ = _ := by rw [lagAt_prefix S hi]

theorem chronological_mass {d : ℕ} (S : Finset ℕ) (v y : ℕ → Euc d) :
    crossMass (fun i ↦ v (lagAt S i)) (fun i ↦ y (lagAt S i)) S.card =
      (∑ N∈S,‖y N‖^2)+rowPairs S (fun M N ↦ |⟪v M,y N⟫|) := by
  unfold crossMass rowMass rowPairs
  rw [sum_add_distrib,lagAt_sum S (fun N ↦ ‖y N‖^2),add_right_inj]
  calc
    _ = ∑ i∈range S.card,∑ M∈S.filter (fun M ↦ lagAt S i<M),|⟪v M,y (lagAt S i)⟫| :=
      sum_congr rfl fun i hi ↦ lagAt_prefix_sum S (mem_range.mp hi) (fun M ↦ |⟪v M,y (lagAt S i)⟫|)
    _ = _ := lagAt_sum S (fun N ↦ ∑ M∈S.filter (fun M ↦ N<M),|⟪v M,y N⟫|)
end LastIterate.Refinement
