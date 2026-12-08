module
public import LastIterate.Dimension.DelayPath
public import LastIterate.Dimension.Experiment

/-! Fixed selector, feasibility and unaltered projections, with the very
same delay construction available also for the whole-space lower bound. -/
public section
namespace LastIterate.Dimension
open Set Metric Real MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section
namespace Axes
variable {k d : ℕ} (A : Axes k d)

theorem path_injective (T : ℕ) {η L γ : ℝ} (hη : 0<η) (hL : 0<L) (hγ : 0<T → 0<γ) :
    Function.Injective (fun i : Fin (T+steps k) ↦ A.path T η L γ i.val) := by
  intro i j h
  change A.path T η L γ i.val=A.path T η L γ j.val at h
  by_cases hi : i.val<T <;> by_cases hj : j.val<T
  · rw [A.path_before _ _ _ _ hi.le,A.path_before _ _ _ _ hj.le] at h
    have he := (A.point_injective h).2
    have hg := hγ (by omega)
    apply Fin.ext
    exact_mod_cast (show (i.val:ℝ)=j.val by
      exact neg_injective (mul_right_cancel₀ hη.ne' (mul_right_cancel₀ hg.ne' he)))
  · rw [A.path_before _ _ _ _ hi.le,A.path_after _ _ _ _ (le_of_not_gt hj)] at h
    have he := (A.point_injective h).2
    have hT : (i.val:ℝ)<T := by exact_mod_cast hi
    have hn := mul_pos (mul_pos (sub_pos.mpr hT) hη) (hγ (by omega))
    unfold offset at he
    nlinarith only [he,hn]
  · rw [A.path_after _ _ _ _ (le_of_not_gt hi),A.path_before _ _ _ _ hj.le] at h
    have he := (A.point_injective h).2
    have hT : (j.val:ℝ)<T := by exact_mod_cast hj
    have hn := mul_pos (mul_pos (sub_pos.mpr hT) hη) (hγ (by omega))
    unfold offset at he
    nlinarith only [he,hn]
  · rw [A.path_after _ _ _ _ (le_of_not_gt hi),A.path_after _ _ _ _ (le_of_not_gt hj)] at h
    have he := (smul_right_injective (CoreSpace k) (mul_pos hη hL).ne') (A.point_injective h).1
    let a : Fin (steps k+1) := ⟨i.val-T,by omega⟩
    let b : Fin (steps k+1) := ⟨j.val-T,by omega⟩
    have hab := congrArg Fin.val (state_injective k (a₁ := a) (a₂ := b) he)
    change i.val-T=j.val-T at hab
    exact Fin.ext (by omega)

theorem path_norm_le (T : ℕ) {η L γ : ℝ} (hη : 0<η) (hL : 0≤L) (hγ : 0≤γ) {i : ℕ} (hi : i≤T+steps k) :
    ‖A.path T η L γ i‖≤η*L*sqrt (steps k)+offset T η γ := by
  by_cases h : i<T
  · rw [A.path_before _ _ _ _ h.le]
    refine (A.point_norm _ _).trans ?_
    rw [norm_zero,zero_add,show -(i:ℝ)*η*γ = -((i:ℝ)*η*γ) by ring,abs_neg,abs_of_nonneg (by positivity)]
    have hcast : (i:ℝ)≤T := by exact_mod_cast h.le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcast hη.le) hγ).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [A.path_after _ _ _ _ (le_of_not_gt h)]
    refine (A.point_norm _ _).trans ?_
    have hb : 0≤offset T η γ := by unfold offset; positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hη.le hL),abs_neg,abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (state_bound k _ (by omega)) (mul_nonneg hη.le hL)) le_rfl

theorem path_min (T : ℕ) {L γ η : ℝ} (hL : 0≤L) :
    A.loss L γ (offset T η γ) (A.point 0 (-offset T η γ))=0 := by simp [A.loss_point hL,value_zero]

theorem delay_example (T : ℕ) {η L γ : ℝ} (hη : 0<η) (hL : 0<L) (hL' : L≤1)
    (hγ : γ∈Icc 0 1) (hg : 0<T → 0<γ) {H : Set (Ambient d)} (hH : Convex ℝ H)
    (hf : ∀ t≤T+steps k,A.path T η L γ t∈H) (hD : ‖A.point 0 (-offset T η γ)‖≤1) :
    ∃ X : Example d (T+steps k) 1 1 η H, X.gap=η*L^2*k/4 := by
  let b := offset T η γ
  let W := A.path T η L γ
  have hv := A.family_unit ⟨hL.le,hL'⟩ hγ
  obtain ⟨g,hgm,hgp,hgs⟩ := exists_finite_selector (A.family L γ) (offsets γ b) hv
    (fun i : Fin (T+steps k) ↦ W i.val) (choice T) (A.path_injective T hη hL hg) (A.path_active T hη hL.le hγ.1)
  have hm : A.point 0 (-b)∈H := by
    have h := hf T (by omega)
    simpa only [A.path_after _ _ _ _ le_rfl,Nat.sub_self,state_zero,smul_zero] using h
  let X : Example d (T+steps k) 1 1 η H := {
    f := A.loss L γ b
    convex := (poly_convex _ _).subset (subset_univ _) hH
    lip := by rw [Real.toNNReal_one]; exact (poly_lip _ _ hv).lipschitzOnWith
    g := g
    measurable := hgm
    unit := fun x _ ↦ (hgs x).1
    supports := fun x _ y _ ↦ (hgs x).2 y
    minpoint := A.point 0 (-b)
    min_mem := hm
    min_dist := hD
    minimizes := isMinOn_iff.mpr fun y _ ↦ (A.path_min T hL.le).le.trans (A.loss_nonneg _ _ _ y)
    W := W
    init := A.path_zero ..
    feasible := hf
    updates := fun i ↦ by
      have hstep := A.path_step T η L γ i
      change IsMinOn (fun y ↦ dist y (W i.val-η • g (W i.val))) H (W (i.val+1))
      rw [hgp i,show W (i.val+1)=W i.val-η • A.family L γ (choice T i) from hstep]
      exact proj_if_feasible _ }
  refine ⟨X,?_⟩
  change A.loss L γ b (A.path T η L γ (T+steps k))-A.loss L γ b (A.point 0 (-b))=_
  rw [A.path_end T hη hL.le,A.path_min T hL.le,sub_zero]

end Axes

@[expose] def delaySlope (T : ℕ) (η B : ℝ) := if T=0 then 0 else min 1 (B/(T*η))
theorem delay_parameters (T : ℕ) {η B : ℝ} (hη : 0<η) (hB : 0<B) :
    delaySlope T η B∈Icc 0 1 ∧ (0<T → 0<delaySlope T η B) ∧
    0≤Axes.offset T η (delaySlope T η B) ∧ Axes.offset T η (delaySlope T η B)≤B := by
  by_cases h : T=0
  · subst T; simp [delaySlope,Axes.offset,hB.le]
  · have ht : (0:ℝ)<T := by exact_mod_cast Nat.pos_of_ne_zero h
    have hte := mul_pos ht hη
    have hp := lt_min zero_lt_one (div_pos hB hte)
    simp only [delaySlope,ite_eq_right h,Axes.offset]
    exact ⟨⟨hp.le,min_le_left ..⟩,fun _ ↦ hp,mul_nonneg hte.le hp.le,
      (mul_le_mul_of_nonneg_left (min_le_right ..) hte.le).trans_eq (by field_simp)⟩

theorem dim_delay {k d n : ℕ} (hd : 2*k+1≤d) (hm : steps k≤n) {η L : ℝ}
    (hη : 0<η) (hL : 0<L) (hL' : L≤1) (hfit : η*L*sqrt (steps k)≤1/2) :
    η*L^2*k/4 ≤ unitWorst d n η := by
  let T := n-steps k
  have ht : T+steps k=n := Nat.sub_add_cancel hm
  let A := (exists_axes hd).some
  let γ := delaySlope T η (1/4)
  obtain ⟨hγ,hg,hb,hb'⟩ := delay_parameters T hη (show (0:ℝ)<1/4 by norm_num)
  have hfeas (i : ℕ) (hi : i≤T+steps k) : A.path T η L γ i∈ballDomain d := by
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact (A.path_norm_le T hη hL.le hγ.1 hi).trans (by linarith only [hfit,hb'])
  have hD : ‖A.point 0 (-Axes.offset T η γ)‖≤1 := by
    refine (A.point_norm _ _).trans ?_
    rw [norm_zero,zero_add,abs_neg,abs_of_nonneg hb]; linarith only [hb']
  obtain ⟨X,hX⟩ := A.delay_example T hη hL hL' hγ hg (convex_closedBall ..) hfeas hD
  rw [← ht,← hX]
  exact X.le_unitWorst

end
end LastIterate.Dimension
