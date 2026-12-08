module
public import LastIterate.Scalar.Expected
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The actual projected explicit and constrained implicit algorithms for the
bounded scalar least-squares example. The formulas apply to every observation,
including at both endpoints of the constraint interval. -/
@[expose] public section
namespace LastIterate.Regression
open Set MeasureTheory
abbrev I := Icc (-1:ℝ) 1
abbrev State := ↥I
abbrev Obs := State × State
/-- Exactly two choices; reuse the built-in two-element type rather
than generating a project-owned native constructor-index implementation. -/
abbrev Method := Bool
abbrev Method.explicit : Method := false
abbrev Method.implicit : Method := true

noncomputable def loss (w : ℝ) (z : Obs) : ℝ := (w*(z.1:ℝ)-z.2)^2/2
noncomputable def slope (w : ℝ) (z : Obs) := (w*(z.1:ℝ)-z.2)*(z.1:ℝ)
noncomputable def tangent (w : ℝ) (z : Obs) (v : ℝ) := loss w z+slope w z*(v-w)
noncomputable def clip (q : ℝ) : State := ⟨max (-1) (min 1 q),le_max_left ..,
    max_le (by norm_num) (min_le_left ..)⟩
theorem clip_of_mem {v : ℝ} (h : v∈I) : (clip v:ℝ)=v := by
  simp [clip,min_eq_right h.2,max_eq_right h.1]
theorem clip_sq (q : ℝ) (v : State) : ((clip q:ℝ)-q)^2 ≤ ((v:ℝ)-q)^2 := by
  rcases le_or_gt q (-1) with h|h
  · rw [show (clip q:ℝ) = -1 by simp [clip,min_eq_right (show q≤1 by linarith),max_eq_left h]]
    apply sq_le_sq' <;> linarith [v.2.1]
  rcases le_or_gt q 1 with h'|h'
  · rw [clip_of_mem ⟨h.le,h'⟩]; simpa using sq_nonneg ((v:ℝ)-q)
  · rw [show (clip q:ℝ)=1 by norm_num [clip,min_eq_left h'.le]]
    have hh : |1-q| ≤ |(v:ℝ)-q| := by rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith [v.2.2])]; linarith [v.2.2]
    exact sq_le_sq.mpr hh

noncomputable def step : Method → ℝ → State → Obs → State
  | .false,η,w,z => clip (w-η*slope w z)
  | .true,η,w,z => clip (((w:ℝ)+η*z.1*z.2)/(1+η*(z.1:ℝ)^2))
noncomputable def model : Method → State → Obs → ℝ → ℝ
  | .false,w,z => tangent w z
  | .true,_,z => fun v ↦ loss v z
theorem deriv_loss (w : ℝ) (z : Obs) : HasDerivAt (fun v ↦ loss v z) (slope w z) w := by
  have h₀ : HasDerivAt (fun v : ℝ ↦ v*(z.1:ℝ)-z.2) (z.1:ℝ) w := by
    convert! (((hasDerivAt_id w).mul_const (z.1:ℝ)).sub (hasDerivAt_const w (z.2:ℝ))) using 1
    ring
  have h := ((hasDerivAt_pow 2 (w*(z.1:ℝ)-z.2)).comp w h₀).div_const 2
  convert! h using 1
  dsimp [slope]; ring

theorem residual (w : State) (z : Obs) : |(w:ℝ)*z.1-z.2|≤2 := by
  have hab (s : State) : |(s:ℝ)|≤1 := abs_le.mpr s.2
  calc _ ≤ |(w:ℝ)*(z.1:ℝ)|+|(z.2:ℝ)| := abs_sub .. 
       _ ≤ 1*1+1 := by rw [abs_mul]; gcongr <;> apply hab
       _ = _ := by norm_num
theorem slope_bound (w : State) (z : Obs) : |slope w z|≤2 := by
  rw [slope,abs_mul]
  calc _ ≤ 2*1 := mul_le_mul (residual w z) (abs_le.mpr z.1.2) (abs_nonneg _) (by norm_num)
       _ = _ := by norm_num
theorem loss_range (w : State) (z : Obs) : 0≤loss w z ∧ loss w z≤2 := by
  constructor
  · dsimp [loss]; positivity
  · have h := (sq_le_sq.mpr (show |(w:ℝ)*(z.1:ℝ)-z.2| ≤ |(2:ℝ)| by simpa using residual w z))
    dsimp [loss]; linarith
theorem support (w v : ℝ) (z : Obs) : tangent w z v ≤ loss v z := by
  dsimp [tangent,loss,slope]; nlinarith only [sq_nonneg ((v-w)*(z.1:ℝ))]
theorem convex_loss (z : Obs) : ConvexOn ℝ I (fun v ↦ loss v z) := by
  refine ⟨convex_Icc ..,?_⟩
  intro v _ w _ s t hs ht hst
  have h := add_le_add (mul_le_mul_of_nonneg_left (support (s*v+t*w) v z) hs)
    (mul_le_mul_of_nonneg_left (support (s*v+t*w) w z) ht)
  simp only [smul_eq_mul]
  convert h using 1
  dsimp [tangent]; rw [show t=1-s by linarith]; ring
theorem lipschitz_loss (z : Obs) : LipschitzOnWith 2 (fun w ↦ loss w z) I := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr; intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  change |loss x z-loss y z| ≤ (2:ℝ)*|x-y|
  have h (u v : State) : loss u z-loss v z ≤ 2*|(u:ℝ)-v| := by
    have hs := support u v z
    have h₁ := le_abs_self (slope u z*((u:ℝ)-v))
    rw [abs_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (slope_bound u z) (abs_nonneg ((u:ℝ)-v))
    dsimp [tangent] at hs; linarith
  exact abs_le.mpr ⟨by have hh := h ⟨y,hy⟩ ⟨x,hx⟩; change loss y z-loss x z≤2*|y-x| at hh
                       rw [abs_sub_comm] at hh; linarith, h ⟨x,hx⟩ ⟨y,hy⟩⟩

theorem model_step (m : Method) {η : ℝ} (hη : 0<η) (w : State) (z : Obs) :
    ProximalModelStep I η 2 w (step m η w z) (model m w z) (fun v ↦ loss v z) := by
  refine ⟨w.2,(step m η w z).2,?_,?_,?_⟩
  · cases m with
    | true => exact convex_loss z
    | false =>
      refine ⟨convex_Icc ..,?_⟩
      intro x _ y _ s t _ _ he
      simp only [model,tangent,smul_eq_mul]
      rw [show t=1-s by linarith]; exact le_of_eq (by ring)
  · apply isMinOn_iff.mpr; intro v hv
    simp only [Real.norm_eq_abs,sq_abs]
    apply (mul_le_mul_iff_of_pos_right (show 0<2*η by positivity)).mp
    simp only [add_mul,div_mul_cancel₀ _ (show 2*η≠0 by positivity)]
    cases m with
    | false =>
      have h := clip_sq ((w:ℝ)-η*slope w z) ⟨v,hv⟩
      dsimp only [model,step,tangent]; linarith only [h]
    | true =>
      let q := ((w:ℝ)+η*z.1*z.2)/(1+η*(z.1:ℝ)^2)
      have hpos : 0 < 1+η*(z.1:ℝ)^2 := by positivity
      have he : q*(1+η*(z.1:ℝ)^2)=(w:ℝ)+η*z.1*z.2 := div_mul_cancel₀ _ hpos.ne'
      have h := mul_le_mul_of_nonneg_right (clip_sq q ⟨v,hv⟩) hpos.le
      change loss (clip q) z*(2*η)+((clip q:ℝ)-w)^2 ≤ loss v z*(2*η)+(v-w)^2
      dsimp only [loss]
      nlinarith only [h,congrArg (fun t : ℝ ↦ t*((clip q:ℝ)-v)) he]
  · intro v hv
    have h := (lipschitz_loss z).dist_le_mul (w:ℝ) w.2 v hv
    rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (w:ℝ) v] at h
    change |loss w z-loss v z| ≤ (2:ℝ)*|v-w| at h
    rw [Real.norm_eq_abs]
    cases m with
    | true =>
      change loss w z-2*|v-w| ≤ loss v z ∧ _
      exact ⟨by linarith only [(le_abs_self _).trans h],le_rfl⟩
    | false =>
      refine ⟨?_,support ..⟩
      have h₁ := (neg_abs_le (slope w z*(v-w))).trans_eq (by rfl)
      rw [abs_mul] at h₁
      have h₂ := mul_le_mul_of_nonneg_right (slope_bound w z) (abs_nonneg (v-w))
      dsimp only [model,tangent]; linarith

theorem measurable_step (m : Method) (η : ℝ) :
    Measurable (fun q : State × Obs ↦ step m η q.1 q.2) := by
  cases m <;> dsimp [step,clip,slope] <;> apply Measurable.subtype_mk <;> fun_prop

end LastIterate.Regression
