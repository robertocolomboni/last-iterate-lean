module

public import LastIterate.Refinement.Moreau
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-! # Smooth strongly convex Moreau regularizations of the original losses -/
public section
namespace LastIterate.Rotation
open Set Filter Refinement
open scoped Topology RealInnerProductSpace

variable {f : ℝ → ℝ}

theorem envelope_formula (o : ProxObjective univ f) {a : ℝ} (ha : 0<a) (x : ℝ) :
    moreau o a ha x = f (o.prox a ha x) + (x-o.prox a ha x)^2/(2*a) := by
  rw [moreau,o.proxDisplacement_eq ha,Real.norm_eq_abs,sq_abs]

@[expose] noncomputable def gradient (o : ProxObjective univ f) (a : ℝ) (ha : 0<a) (x : ℝ) :=
  (x-o.prox a ha x)/a

theorem envelope_quadratic (o : ProxObjective univ f) {a : ℝ} (ha : 0<a) (x y : ℝ) :
    0 ≤ moreau o a ha y - moreau o a ha x - (y-x)*gradient o a ha x ∧
    moreau o a ha y - moreau o a ha x - (y-x)*gradient o a ha x ≤ (y-x)^2/(2*a) := by
  let p := o.prox a ha x
  let q := o.prox a ha y
  have h₁ := o.prox_support ha x q (mem_univ _)
  change f p + inner ℝ (a⁻¹ • (x-p)) (q-p) ≤ f q at h₁
  rw [Real.inner_apply,smul_eq_mul] at h₁
  have h₂ := moreau_test o ha y (u := p) (mem_univ _)
  rw [Real.norm_eq_abs,sq_abs] at h₂
  simp only [envelope_formula, gradient] at h₂ ⊢
  change f q+(y-q)^2/(2*a) ≤ f p+(y-p)^2/(2*a) at h₂
  change 0 ≤ f q+(y-q)^2/(2*a)-(f p+(x-p)^2/(2*a))-(y-x)*((x-p)/a) ∧
    f q+(y-q)^2/(2*a)-(f p+(x-p)^2/(2*a))-(y-x)*((x-p)/a) ≤ (y-x)^2/(2*a)
  field_simp at h₁ h₂ ⊢
  constructor
  · nlinarith only [h₁,sq_nonneg ((y-x)-(q-p))]
  · linarith only [h₂]

theorem envelope_hasDerivAt (o : ProxObjective univ f) {a : ℝ} (ha : 0<a) (x : ℝ) :
    HasDerivAt (moreau o a ha) (gradient o a ha x) x := by
  rw [hasDerivAt_iff_tendsto]
  have hlim : Tendsto (fun y : ℝ ↦ |y-x| / (2*a)) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ |y-x|/(2*a)) :=
      (continuous_id.sub continuous_const).abs.div_const _
    simpa using hc.continuousAt (x := x) |>.tendsto
  apply squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) _ hlim
  intro y
  obtain ⟨hl,hu⟩ := envelope_quadratic o ha x y
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg hl]
  by_cases h : y=x
  · simp [h]
  · have hab : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr h)
    calc
      _ ≤ |y-x|⁻¹*((y-x)^2/(2*a)) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hab.le)
      _ = _ := by rw [← sq_abs (y-x)]; field_simp

theorem gradient_mono (o : ProxObjective univ f) {a : ℝ} (ha : 0<a) :
    Monotone (gradient o a ha) := by
  intro x y h
  rcases eq_or_lt_of_le h with rfl | h
  · rfl
  have h₁ := (envelope_quadratic o ha x y).1
  have h₂ := (envelope_quadratic o ha y x).1
  by_contra! hg
  nlinarith only [h₁,h₂,mul_pos (sub_pos.mpr h) (sub_pos.mpr hg)]

theorem gradient_continuous (o : ProxObjective univ f) {a : ℝ} (ha : 0<a) :
    Continuous (gradient o a ha) :=
  (o.prox_and_residual_lipschitz ha).2.continuous.div_const _

theorem envelope_error (o : ProxObjective univ f) {L : NNReal}
    (hL : LipschitzOnWith L f univ) {a : ℝ} (ha : 0<a) (x : ℝ) :
    0 ≤ f x - moreau o a ha x ∧ f x - moreau o a ha x ≤ a*L^2/2 := by
  constructor
  · exact sub_nonneg.mpr (by simpa using moreau_test o ha x (u := x) (mem_univ _))
  · let p := o.prox a ha x
    have hl := (le_abs_self _).trans (hL.norm_sub_le (mem_univ x) (mem_univ p))
    rw [envelope_formula]
    change f x-(f p + (x-p)^2/(2*a)) ≤ a*L^2/2
    rw [Real.norm_eq_abs] at hl
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hl ha.le, sq_nonneg (a*L-|x-p|),sq_abs (x-p)]

@[expose] noncomputable def regular (o : ProxObjective univ f) (a : ℝ) (ha : 0<a) (x : ℝ) :=
  moreau o a ha x + a*x^2/2

@[expose] noncomputable def regularGrad (o : ProxObjective univ f) (a : ℝ) (ha : 0<a) (x : ℝ) :=
  gradient o a ha x+a*x

theorem regular_deriv (o : ProxObjective univ f) {a : ℝ} (ha : 0<a) (x : ℝ) :
    HasDerivAt (regular o a ha) (regularGrad o a ha x) x := by
  convert! (envelope_hasDerivAt o ha x).add
    (((((hasDerivAt_id x).pow 2).const_mul a)).div_const 2) using 1
  simp [regularGrad]; ring

theorem regularGrad_cont (o : ProxObjective univ f) {a : ℝ} (ha : 0<a) :
    Continuous (regularGrad o a ha) :=
  (gradient_continuous o ha).add (continuous_const.mul continuous_id)

theorem regularGrad_strong (o : ProxObjective univ f) {a : ℝ} (ha : 0<a) {x y : ℝ} (h : x≤y) :
    a*(y-x) ≤ regularGrad o a ha y - regularGrad o a ha x := by
  unfold regularGrad
  nlinarith only [gradient_mono o ha h]

theorem regular_convex (o : ProxObjective univ f) {a : ℝ} (ha : 0<a) :
    ConvexOn ℝ univ (regular o a ha) := by
  apply Monotone.convexOn_univ_of_deriv (fun x ↦ (regular_deriv o ha x).differentiableAt)
  intro x y h
  rw [(regular_deriv o ha x).deriv,(regular_deriv o ha y).deriv]
  linarith only [regularGrad_strong o ha h,mul_nonneg ha.le (sub_nonneg.mpr h)]

end LastIterate.Rotation
