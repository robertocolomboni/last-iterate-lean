module
public import LastIterate.Dimension.Diameter
import Mathlib.Analysis.Normed.Module.Convex

/-! The bounded and unrestricted absolute-value examples in the dimension
lower bound, with the same single Borel supporting selector in both cases. -/
public section
namespace LastIterate.Dimension
open Set MeasureTheory
noncomputable section

@[expose] def signHalf (x : ℝ) : ℝ := if x=0 then 1/2 else if 0<x then 1 else -1

theorem signHalf_zero : signHalf 0=1/2 := by simp [signHalf]
theorem signHalf_pos {x : ℝ} (h : 0<x) : signHalf x=1 := by simp [signHalf,ne_of_gt h,h]
theorem signHalf_neg {x : ℝ} (h : x<0) : signHalf x= -1 := by simp [signHalf,ne_of_lt h,not_lt.mpr h.le]
theorem signHalf_measurable : Measurable signHalf :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite isOpen_Ioi.measurableSet measurable_const measurable_const)
theorem signHalf_unit (x : ℝ) : |signHalf x|≤1 := by
  unfold signHalf; split_ifs <;> norm_num
theorem signHalf_supports (x y : ℝ) : |x|+signHalf x*(y-x)≤|y| := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [abs_of_neg h,signHalf_neg h]; linarith only [neg_le_abs y]
  · rw [signHalf_zero,abs_zero]; linarith only [le_abs_self y,abs_nonneg y]
  · rw [abs_of_pos h,signHalf_pos h]; linarith only [le_abs_self y]

@[expose] def cycle (m : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -m
  | t+2 => -cycle m (t+1)

theorem cycle_cases (m : ℝ) (t : ℕ) : cycle m (t+1)= -m ∨ cycle m (t+1)=m := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih => rcases ih with h|h <;> simp [cycle,h]

theorem absolute_record {S : Set ℝ} {m η : ℝ} {n : ℕ} (hn : 0<n) (hm : 0<m)
    (hz : 0∈S) (hl : -m∈S) (hr : m∈S)
    (p₀ : IsMinOn (fun y ↦ dist y (-η/2)) S (-m))
    (pp : IsMinOn (fun y ↦ dist y (η-m)) S m)
    (pm : IsMinOn (fun y ↦ dist y (m-η)) S (-m)) :
    ∃ X : ScalarRecord S n η,X.f (X.w n)-X.f X.u=m := by
  let X : ScalarRecord S n η := {
    f := abs
    convex := convexOn_univ_norm
    lip := lipschitzWith_one_norm
    g := signHalf
    measurable := signHalf_measurable
    unit := signHalf_unit
    supports := signHalf_supports
    u := 0
    feasible_u := hz
    radius := by norm_num
    minimizes := isMinOn_iff.mpr fun x _ ↦ by simp
    w := cycle m
    init := rfl
    feasible := fun t _ ↦ by
      cases t with
      | zero => exact hz
      | succ t => rcases cycle_cases m t with h|h <;> rw [h] <;> assumption
    projects := fun i ↦ by
      cases hi : i.val with
      | zero => simpa only [cycle,signHalf_zero,zero_sub,neg_div,mul_one_div] using p₀
      | succ t =>
        change IsMinOn (fun y ↦ dist y (cycle m (t+1)-η*signHalf (cycle m (t+1)))) S (-cycle m (t+1))
        rcases cycle_cases m t with h|h
        · simpa only [h,signHalf_neg (neg_lt_zero.mpr hm),mul_neg_one,sub_neg_eq_add,neg_add_eq_sub,neg_neg] using pp
        · simpa only [h,signHalf_pos hm,mul_one] using pm }
  refine ⟨X,?_⟩
  change |cycle m n|-|0|=m
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rcases cycle_cases m t with h|h <;> simp [h,abs_of_pos hm]

theorem proj_own (x : ℝ) (S : Set ℝ) : IsMinOn (fun y ↦ dist y x) S x :=
  isMinOn_iff.mpr fun y _ ↦ by simp

theorem proj_lower {x : ℝ} (hx : x≤ -1) :
    IsMinOn (fun y ↦ dist y x) (Icc (-1) 1) (-1) := by
  apply isMinOn_iff.mpr
  intro y hy
  simp only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr (hx.trans hy.1))]
  linarith only [hy.1]
theorem proj_upper {x : ℝ} (hx : 1≤x) :
    IsMinOn (fun y ↦ dist y x) (Icc (-1) 1) 1 := by
  apply isMinOn_iff.mpr
  intro y hy
  simp only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (sub_nonpos.mpr (hy.2.trans hx))]
  linarith only [hy.2]

theorem absolute_ball {d n : ℕ} (hd : 0<d) (hn : 0<n) {η : ℝ} (hη : 0<η) :
    min 1 (η/2)≤unitWorst d n η := by
  let m := min 1 (η/2)
  have hm : 0<m := lt_min zero_lt_one (by linarith)
  have hm' : m≤1 := min_le_left .. 
  obtain ⟨X,hX⟩ := absolute_record (S:=Icc (-1) 1) (η:=η) hn hm (by norm_num)
    (show -m∈Icc (-1) 1 from ⟨by linarith,by linarith⟩) (show m∈Icc (-1) 1 from ⟨by linarith,hm'⟩)
    (by by_cases h : η/2≤1
        · simpa only [m,min_eq_right h,neg_div] using proj_own (-η/2) _
        · rw [show m=1 from min_eq_left (le_of_not_ge h)]; exact proj_lower (by linarith))
    (by by_cases h : η/2≤1
        · rw [show η-m=m by dsimp [m]; rw [min_eq_right h]; ring]; exact proj_own ..
        · rw [show m=1 from min_eq_left (le_of_not_ge h)]; exact proj_upper (by linarith))
    (by by_cases h : η/2≤1
        · rw [show m-η= -m by dsimp [m]; rw [min_eq_right h]; ring]; exact proj_own ..
        · rw [show m=1 from min_eq_left (le_of_not_ge h)]; exact proj_lower (by linarith))
  exact hX.ge.trans (lift_ball hd X)

theorem absolute_univ {d n : ℕ} (hd : 0<d) (hn : 0<n) {η : ℝ} (hη : 0<η) :
    ∃ Y : Example d n 1 1 η univ,Y.gap=η/2 := by
  obtain ⟨X,hX⟩ := absolute_record (S:=univ) (η:=η) hn (show 0<η/2 by linarith) trivial trivial trivial
    (by rw [neg_div]; exact proj_own ..)
    (by rw [show η-η/2=η/2 by ring]; exact proj_own ..)
    (by rw [show η/2-η= -(η/2) by ring]; exact proj_own ..)
  obtain ⟨Y,hY⟩ := lift_univ hd X
  exact ⟨Y,hY.trans hX⟩

end
end LastIterate.Dimension
