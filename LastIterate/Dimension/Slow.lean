module
public import LastIterate.Dimension.Absolute

/-! Slow affine drift on the ball, and a shifted absolute value with an
attained minimum on the full space. -/
public section
namespace LastIterate.Dimension
open Set MeasureTheory
noncomputable section

@[expose] def slowSlope (n : ℕ) (η : ℝ) := min 1 (1/(2*n*η))
@[expose] def drift (η a : ℝ) (t : ℕ) := t*η*a

theorem slow_params {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η) :
    0<slowSlope n η ∧ slowSlope n η≤1 ∧ drift η (slowSlope n η) n≤1/2 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hne := mul_pos hn' hη
  refine ⟨lt_min zero_lt_one (by positivity),min_le_left ..,?_⟩
  change (n:ℝ)*η*min 1 (1/(2*n*η))≤1/2
  apply (mul_le_mul_of_nonneg_left (min_le_right ..) hne.le).trans_eq
  field_simp

theorem slow_floor {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η) :
    min 1 ((n:ℝ)*η)⁻¹ /4≤slowSlope n η/2 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have heq : 1/(2*n*η)=((n:ℝ)*η)⁻¹/2 := by field_simp
  unfold slowSlope
  rw [heq]
  rcases le_total 1 (((n:ℝ)*η)⁻¹/2) with h|h
  · rw [min_eq_left h]; linarith only [min_le_left 1 (((n:ℝ)*η)⁻¹)]
  · rw [min_eq_right h]; linarith only [min_le_right 1 (((n:ℝ)*η)⁻¹)]

theorem drift_interval {n t : ℕ} {η a : ℝ} (hη : 0≤η) (ha : 0≤a) (ht : t≤n)
    (hend : drift η a n≤1/2) : drift η a t∈Icc 0 (1/2) := by
  refine ⟨by unfold drift; positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hη) ha).trans hend

theorem drift_succ (t : ℕ) (η a : ℝ) : drift η a (t+1)=drift η a t-η*(-a) := by
  unfold drift; push_cast; ring

private theorem scaled_lip {a : ℝ} (ha : 0≤a) (ha' : a≤1) {f : ℝ → ℝ}
    (hf : ∀ x y, |f x-f y|≤|x-y|) : LipschitzWith 1 (fun x ↦ a*f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg ha,NNReal.coe_one,one_mul]
  exact (mul_le_mul_of_nonneg_left (hf x y) ha).trans (by
    simpa using mul_le_mul_of_nonneg_right ha' (abs_nonneg (x-y)))

theorem slow_affine_ball {n d : ℕ} (hd : 0<d) (hn : 0<n) {η : ℝ} (hη : 0<η) :
    slowSlope n η/2≤unitWorst d n η := by
  let a := slowSlope n η
  obtain ⟨ha,ha',hend⟩ := slow_params hn hη
  let X : ScalarRecord (Icc (-1) 1) n η := {
    f := fun x ↦ a*(-x)
    convex := ⟨convex_univ,fun x _ y _ s t _ _ _ ↦ by simp only [smul_eq_mul]; apply le_of_eq; ring⟩
    lip := scaled_lip ha.le ha' (fun x y ↦ by rw [show -x- -y= -(x-y) by ring,abs_neg])
    g := fun _ ↦ -a
    measurable := measurable_const
    unit := fun _ ↦ by rw [abs_neg,abs_of_pos ha]; exact ha'
    supports := fun x y ↦ le_of_eq (by ring)
    u := 1
    feasible_u := by norm_num
    radius := by norm_num
    minimizes := isMinOn_iff.mpr fun x hx ↦ mul_le_mul_of_nonneg_left (neg_le_neg hx.2) ha.le
    w := drift η a
    init := by simp [drift]
    feasible := fun t ht ↦ by
      obtain ⟨hl,hr⟩ := drift_interval hη.le ha.le ht hend
      exact ⟨by linarith,by linarith⟩
    projects := fun i ↦ by rw [drift_succ]; exact proj_own .. }
  refine le_trans ?_ (lift_ball hd X)
  change a/2≤a* -(drift η a n)-a* -1
  linarith only [mul_le_mul_of_nonneg_left hend ha.le]

theorem slow_shift_univ {n d : ℕ} (hd : 0<d) (hn : 0<n) {η : ℝ} (hη : 0<η) :
    ∃ Y : Example d n 1 1 η univ,slowSlope n η/2≤Y.gap := by
  let a := slowSlope n η
  obtain ⟨ha,ha',hend⟩ := slow_params hn hη
  let X : ScalarRecord univ n η := {
    f := fun x ↦ a*|x-1|
    convex := by
      refine ⟨convex_univ,fun x _ y _ s t hs ht hst ↦ ?_⟩
      simp only [smul_eq_mul]
      have hz : s*x+t*y-1=s*(x-1)+t*(y-1) := by linarith only [hst]
      rw [hz]
      have hv := abs_add_le (s*(x-1)) (t*(y-1))
      rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht] at hv
      linarith only [mul_le_mul_of_nonneg_left hv ha.le]
    lip := scaled_lip ha.le ha' (fun x y ↦ by
      simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x-1) (y-1))
    g := fun x ↦ a*signHalf (x-1)
    measurable := measurable_const.mul (signHalf_measurable.comp (measurable_id.sub_const 1))
    unit := fun x ↦ by
      rw [abs_mul,abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left (signHalf_unit (x-1)) ha.le).trans (by simpa using ha')
    supports := fun x y ↦ by
      have hv := signHalf_supports (x-1) (y-1)
      rw [sub_sub_sub_cancel_right] at hv
      linarith only [mul_le_mul_of_nonneg_left hv ha.le]
    u := 1
    feasible_u := trivial
    radius := by norm_num
    minimizes := isMinOn_iff.mpr fun x _ ↦ by
      simpa only [sub_self,abs_zero,mul_zero] using mul_nonneg ha.le (abs_nonneg (x-1))
    w := drift η a
    init := by simp [drift]
    feasible := fun _ _ ↦ trivial
    projects := fun i ↦ by
      obtain ⟨_,hr⟩ := drift_interval hη.le ha.le i.isLt.le hend
      rw [signHalf_neg (show drift η a i.val-1<0 by linarith),mul_neg_one,drift_succ]
      exact proj_own .. }
  obtain ⟨Y,hY⟩ := lift_univ hd X
  refine ⟨Y,hY.ge.trans' ?_⟩
  change a/2≤a*|drift η a n-1|-a*|1-1|
  rw [sub_self,abs_zero,mul_zero,sub_zero,abs_of_nonpos (by linarith : drift η a n-1≤0)]
  linarith only [mul_le_mul_of_nonneg_left hend ha.le]

end
end LastIterate.Dimension
