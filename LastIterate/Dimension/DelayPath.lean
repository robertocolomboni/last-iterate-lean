module
public import LastIterate.Dimension.Axes
import Mathlib.Tactic.Module

/-! Affine extra coordinate and exact chronological splicing of the T
delay updates with the scaled core. -/
public section
namespace LastIterate.Dimension.Axes
open Set Real MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section
variable {k d : ℕ} (A : Axes k d)

abbrev Labels (k : ℕ) := Option (Option (Index k))
@[expose] def family (L γ : ℝ) : Labels k → Ambient d
  | none => γ • A.axis
  | some j => L • A.embed (plane j)
@[expose] def offsets {k : ℕ} (γ b : ℝ) : Labels k → ℝ := fun j ↦ j.elim (γ*b) (fun _ ↦ 0)
@[expose] def loss (L γ b : ℝ) := poly (A.family L γ) (offsets γ b)

theorem score_axis (L γ b t : ℝ) (u : CoreSpace k) :
    score (A.family L γ) (offsets γ b) none (A.point u t)=γ*(t+b) := by
  simp [score,family,offsets,real_inner_smul_left,A.axis_score,mul_add]
theorem score_core (L γ b t : ℝ) (u : CoreSpace k) (j : Option (Index k)) :
    score (A.family L γ) (offsets γ b) (some j) (A.point u t)=L*⟪plane j,u⟫_ℝ := by
  simp [score,family,offsets,real_inner_smul_left,A.core_score]

theorem family_unit {L γ : ℝ} (hL : L∈Icc 0 1) (hγ : γ∈Icc 0 1) (j : Labels k) : ‖A.family L γ j‖≤1 := by
  cases j with
  | none => simpa only [family,norm_smul,Real.norm_eq_abs,abs_of_nonneg hγ.1,A.unit,mul_one] using hγ.2
  | some j =>
    simp only [family,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL.1,A.embed.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) hL.2).trans (plane_unit j)

theorem loss_nonneg (L γ b : ℝ) (x : Ambient d) : 0≤A.loss L γ b x := by
  simpa only [family,offsets,score,plane,Option.elim_some,Option.elim_none,map_zero,smul_zero,inner_zero_left,add_zero,loss]
    using score_le (A.family L γ) (offsets γ b) (some none) x

theorem loss_point {L : ℝ} (hL : 0≤L) (γ b t : ℝ) (u : CoreSpace k) :
    A.loss L γ b (A.point u t)=max (L*value u) (γ*(t+b)) := by
  apply le_antisymm
  · apply poly_le
    intro j
    cases j with
    | none => rw [A.score_axis]; exact le_max_right .. 
    | some j =>
      rw [A.score_core]
      have h := score_le (plane (k := k)) (fun _ ↦ 0) j u
      simp only [score,add_zero] at h
      exact (mul_le_mul_of_nonneg_left h hL).trans (le_max_left ..)
  · apply max_le
    · obtain ⟨j,hj⟩ := poly_attained (plane (k := k)) (fun _ ↦ 0) u
      change value u=score plane (fun _ ↦ 0) j u at hj
      simp only [score,add_zero] at hj
      rw [hj,← A.score_core]
      exact score_le .. 
    · rw [← A.score_axis]
      exact score_le ..

@[expose] def offset (T : ℕ) (η γ : ℝ) := T*η*γ

@[expose] def path (T : ℕ) (η L γ : ℝ) (s : ℕ) : Ambient d :=
  if s<T then A.point 0 (-(s:ℝ)*η*γ)
  else A.point ((η*L) • state k (s-T)) (-offset T η γ)

theorem path_before (T : ℕ) (η L γ : ℝ) {s : ℕ} (hs : s≤T) :
    A.path T η L γ s=A.point 0 (-(s:ℝ)*η*γ) := by
  rcases hs.lt_or_eq with h|rfl
  · simp [path,h]
  · simp [path,state_zero,offset]
theorem path_after (T : ℕ) (η L γ : ℝ) {s : ℕ} (hs : T≤s) :
    A.path T η L γ s=A.point ((η*L) • state k (s-T)) (-offset T η γ) := by simp [path,not_lt.mpr hs]
theorem path_zero (T : ℕ) (η L γ : ℝ) : A.path T η L γ 0=0 := by
  rw [A.path_before _ _ _ _ (Nat.zero_le _)]
  simp [point]

@[expose] def choice (T : ℕ) (i : Fin (T+steps k)) : Labels k :=
  if h : i.val<T then none else some (some (label k ⟨i.val-T,by omega⟩))

theorem path_step (T : ℕ) (η L γ : ℝ) (i : Fin (T+steps k)) :
    A.path T η L γ (i.val+1)=A.path T η L γ i.val-η • A.family L γ (choice T i) := by
  by_cases h : i.val<T
  · rw [A.path_before _ _ _ _ (show i.val+1≤T by omega),A.path_before _ _ _ _ h.le]
    simp only [choice,dite_eq_left h,family,point,map_zero,zero_add,Nat.cast_add_one]
    module
  · let j : Fin (steps k) := ⟨i.val-T,by omega⟩
    rw [A.path_after _ _ _ _ (show T ≤ i.val+1 by omega),A.path_after _ _ _ _ (le_of_not_gt h)]
    rw [show i.val+1-T=j.val+1 by dsimp [j]; omega,(state_update j).1]
    simp only [choice,dite_eq_right h,family,plane,Option.elim_some,point,map_smul,map_sub]
    change (η*L) • (A.embed (state k j.val)-A.embed (direction (label k j)))+_=
      (η*L) • A.embed (state k j.val)+_-η • L • A.embed (direction (label k j))
    module

theorem path_active (T : ℕ) {η L γ : ℝ} (hη : 0<η) (hL : 0≤L) (hγ : 0≤γ) (i : Fin (T+steps k)) :
    A.loss L γ (offset T η γ) (A.path T η L γ i.val)=
      score (A.family L γ) (offsets γ (offset T η γ)) (choice T i) (A.path T η L γ i.val) := by
  by_cases h : i.val<T
  · rw [A.path_before _ _ _ _ h.le,A.loss_point hL]
    simp only [choice,dite_eq_left h,A.score_axis,value_zero,mul_zero]
    apply max_eq_right
    apply mul_nonneg hγ
    have hi : (i.val:ℝ)≤T := by exact_mod_cast h.le
    dsimp [offset]
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) hη.le) hγ]
  · let j : Fin (steps k) := ⟨i.val-T,by omega⟩
    rw [A.path_after _ _ _ _ (le_of_not_gt h),A.loss_point hL]
    simp only [choice,dite_eq_right h,A.score_core,plane,Option.elim_some,neg_add_cancel,mul_zero,
      value_smul (mul_nonneg hη.le hL),real_inner_smul_right]
    rw [max_eq_left (mul_nonneg hL (mul_nonneg (mul_nonneg hη.le hL) (value_nonneg _)))]
    exact congrArg (fun x : ℝ ↦ L*(η*L*x)) (state_update j).2

theorem path_end (T : ℕ) {η L γ : ℝ} (hη : 0<η) (hL : 0≤L) :
    A.loss L γ (offset T η γ) (A.path T η L γ (T+steps k))=η*L^2*k/4 := by
  rw [A.path_after _ _ _ _ (by omega),A.loss_point hL,Nat.add_sub_cancel_left,value_smul (mul_nonneg hη.le hL),terminal_value]
  rw [neg_add_cancel,mul_zero,max_eq_left (by positivity)]; ring

end
end LastIterate.Dimension.Axes
