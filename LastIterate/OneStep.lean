module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.LeftRightNhds

/-!
# The manuscript's one-step inequality (label `models`, equation `step`)

`proximal_three_point` derives the model inequality from optimality, including
the segment argument at a boundary point. `one_step` then applies the two
model bounds. `one_step_ae` puts the comparator *inside* the almost-everywhere
quantifier, so that it may be chosen after the observations are known.
-/

public section

namespace LastIterate

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation `update` and the two sides of `model` at a single realization.
`loss` is the sampled loss with its observation held fixed. Only values on `H`
are used, so no properties of the model outside the feasible set are imposed. -/
structure ProximalModelStep (H : Set E) (η G : ℝ) (prev next : E)
    (model loss : E → ℝ) : Prop where
  prev_mem : prev ∈ H
  next_mem : next ∈ H
  convex_model : ConvexOn ℝ H model
  minimizes : IsMinOn (fun v ↦ model v + ‖v - prev‖ ^ 2 / (2 * η)) H next
  model_bounds : ∀ v ∈ H, loss prev - G * ‖v - prev‖ ≤ model v ∧ model v ≤ loss v

private theorem squared_segment (p x u : E) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(1 - t) • x + t • u - p‖ ^ 2 =
      (1 - t) * ‖x - p‖ ^ 2 + t * ‖u - p‖ ^ 2 - t * (1 - t) * ‖x - u‖ ^ 2 := by
  have hv : (1 - t) • x + t • u - p = (1 - t) • (x - p) + t • (u - p) := by module
  have hd : (x - p) - (u - p) = x - u := by module
  have hp := norm_sub_sq_real (x - p) (u - p)
  rw [hd] at hp
  rw [hv, hp, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_of_nonneg (sub_nonneg.mpr ht'), Real.norm_of_nonneg ht]
  ring

/-- Direct convex-segment proof of the specialized strong-convexity estimate.
No differentiability of the model,
unconstrained minimization, or pre-existing three-point inequality is assumed. -/
theorem proximal_three_point_core {H : Set E} {model : E → ℝ} {p x u : E} {η : ℝ}
    (hη : 0 < η) (hx : x ∈ H) (hu : u ∈ H) (hcv : ConvexOn ℝ H model)
    (hmin : IsMinOn (fun v ↦ model v + ‖v - p‖ ^ 2 / (2 * η)) H x) :
    2 * η * (model x - model u) ≤ ‖p - u‖ ^ 2 - ‖x - u‖ ^ 2 - ‖x - p‖ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ‖u - p‖ ^ 2 - (1 - t) * ‖x - u‖ ^ 2 - ‖x - p‖ ^ 2
  have hseg (t : ℝ) (ht : 0 < t) (ht' : t < 1) : 2 * η * (model x - model u) ≤ f t := by
    have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
    have hab : 1 - t + t = 1 := sub_add_cancel _ _
    have hmem := hcv.1 hx hu ha ht.le hab
    have hmod : model ((1 - t) • x + t • u) ≤ (1 - t) * model x + t * model u :=
      hcv.2 hx hu ha ht.le hab
    have hmix := (isMinOn_iff.mp hmin _ hmem).trans
      (add_le_add hmod (le_refl (‖(1 - t) • x + t • u - p‖ ^ 2 / (2 * η))))
    change model x + ‖x - p‖ ^ 2 / (2 * η) ≤
      (1 - t) * model x + t * model u + ‖(1 - t) • x + t • u - p‖ ^ 2 / (2 * η) at hmix
    rw [squared_segment p x u t ht.le ht'.le] at hmix
    have hd : 0 < 2 * η := mul_pos (by norm_num) hη
    have hscaled := mul_le_mul_of_nonneg_right hmix hd.le
    simp only [add_mul, div_mul_cancel₀ _ hd.ne'] at hscaled
    apply (mul_le_mul_iff_of_pos_left ht).mp
    dsimp [f]
    linarith only [hscaled]
  have hf : Continuous f :=
    (continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)).sub
      continuous_const
  have hzero : 2 * η * (model x - model u) ≤ f 0 := by
    apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) hf.continuousWithinAt
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hseg t ht.1 ht.2
  simpa only [f, sub_zero, one_mul, norm_sub_rev u p] using hzero

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
theorem proximal_penalized_gap {H : Set E} {model : E → ℝ} {p x u : E} {η : ℝ}
    (hη : 0 < η) (hx : x ∈ H) (hu : u ∈ H) (hcv : ConvexOn ℝ H model)
    (hmin : IsMinOn (fun v ↦ model v + ‖v - p‖ ^ 2 / (2 * η)) H x) :
    model x+‖x-p‖^2/(2*η)+‖u-x‖^2/(2*η)≤model u+‖u-p‖^2/(2*η) := by
  have h := proximal_three_point_core hη hx hu hcv hmin
  have hp : 0<2*η := by positivity
  apply (mul_le_mul_iff_of_pos_right hp).mp
  simp only [add_mul,div_mul_cancel₀ _ hp.ne',norm_sub_rev u p,norm_sub_rev u x]
  linarith only [h]

/-- Rearranging (11) gives precisely (12), retaining the negative squared
displacement term. The downstream proof uses this form. -/
theorem proximal_three_point {H : Set E} {model : E → ℝ} {p x u : E} {η : ℝ}
    (hη : 0 < η) (hx : x ∈ H) (hu : u ∈ H) (hcv : ConvexOn ℝ H model)
    (hmin : IsMinOn (fun v ↦ model v + ‖v - p‖ ^ 2 / (2 * η)) H x) :
    2 * η * (model x - model u) ≤ ‖p - u‖ ^ 2 - ‖x - u‖ ^ 2 - ‖x - p‖ ^ 2 := by
  have hp : 0<2*η := by positivity
  have h := mul_le_mul_of_nonneg_right (proximal_penalized_gap hη hx hu hcv hmin) hp.le
  simp only [add_mul,div_mul_cancel₀ _ hp.ne',norm_sub_rev u p,norm_sub_rev u x] at h
  linarith only [h]

/-- The deterministic one-step estimate, with the manuscript's exact remainder. -/
theorem one_step {H : Set E} {η G : ℝ} {p x u : E} {model loss : E → ℝ}
    (hη : 0 < η) (h : ProximalModelStep H η G p x model loss) (hu : u ∈ H) :
    2 * η * (loss p - loss u) ≤ ‖p - u‖ ^ 2 - ‖x - u‖ ^ 2 + η ^ 2 * G ^ 2 := by
  have hprox := proximal_three_point hη h.next_mem hu h.convex_model h.minimizes
  have hbounds : loss p - loss u ≤ model x - model u + G * ‖x - p‖ := by
    linarith only [(h.model_bounds x h.next_mem).1, (h.model_bounds u hu).2]
  have hscaled := mul_le_mul_of_nonneg_left hbounds (mul_nonneg (by norm_num) hη.le : 0 ≤ 2 * η)
  linarith only [hscaled, hprox, sq_nonneg (η * G - ‖x - p‖)]

/-- Manuscript Lemma `models`. Step `i : Fin n` uses the observation numbered
`i.val + 1`: the old iterate is `W i.val` and the new one is `W (i.val + 1)`.
The full-measure event is independent of both the time and the comparator. -/
theorem one_step_ae {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {H : Set E} {η G : ℝ} (hη : 0 < η) (W : ℕ → Ω → E) (sample : Fin n → Ω → Z)
    (loss : E → Z → ℝ) (model : Fin n → Ω → E → ℝ)
    (hstep : ∀ i : Fin n, ∀ᵐ ω ∂μ, ProximalModelStep H η G (W i.val ω) (W (i.val + 1) ω)
      (model i ω) (fun v ↦ loss v (sample i ω))) :
    ∀ᵐ ω ∂μ, ∀ i : Fin n, ∀ u ∈ H,
      2 * η * (loss (W i.val ω) (sample i ω) - loss u (sample i ω)) ≤
        ‖W i.val ω - u‖ ^ 2 - ‖W (i.val + 1) ω - u‖ ^ 2 + η ^ 2 * G ^ 2 := by
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  intro i u hu
  exact one_step hη (hω i) hu

end LastIterate
