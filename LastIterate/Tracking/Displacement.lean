module

public import LastIterate.Tracking.Moments
import Mathlib.Tactic.FieldSimp

/-! The canonical scalar proximal displacement and the 36-step lookback
in `orbit:diss`. No stochastic error term is replaced by its mean here. -/

public section
namespace LastIterate
open Set Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ}

namespace ProxObjective

/-- r_λ(x). A zero value is used at nonpositive λ only to totalize the
notation (all manuscript claims below use positive λ). -/
@[expose] noncomputable def proxDisplacement (o : ProxObjective H F) (t : ℝ) (x : E) : ℝ :=
  if h : 0 < t then ‖x - o.prox t h x‖ else 0

theorem proxDisplacement_eq (o : ProxObjective H F) {t : ℝ} (ht : 0 < t) (x : E) :
    o.proxDisplacement t x = ‖x-o.prox t ht x‖ := by simp [proxDisplacement,ht]

theorem proxDisplacement_lipschitz (o : ProxObjective H F) {t : ℝ} (ht : 0 < t) :
    LipschitzWith 1 (o.proxDisplacement t) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [o.proxDisplacement_eq ht, o.proxDisplacement_eq ht, Real.dist_eq, dist_eq_norm]
  exact (abs_norm_sub_norm_le _ _).trans ((o.prox_and_residual_lipschitz ht).2.norm_sub_le x y)

theorem proxDisplacement_mono (o : ProxObjective H F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (x : E) : o.proxDisplacement a x ≤ o.proxDisplacement b x := by
  obtain rfl | hlt := hab.eq_or_lt
  · exact le_rfl
  have hb := ha.trans hlt
  let u := o.prox a ha x
  let v := o.prox b hb x
  have hu := o.prox_spec ha x
  have hv := o.prox_spec hb x
  have h₁ := isMinOn_iff.mp hu.2 v hv.1
  have h₂ := isMinOn_iff.mp hv.2 u hu.1
  change F u + ‖u-x‖^2/(2*a) ≤ F v + ‖v-x‖^2/(2*a) at h₁
  change F v + ‖v-x‖^2/(2*b) ≤ F u + ‖u-x‖^2/(2*b) at h₂
  field_simp at h₁ h₂
  have hsq : 0 ≤ (b-a)*(‖v-x‖^2-‖u-x‖^2) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hb.le, mul_le_mul_of_nonneg_right h₂ ha.le]
  have hd := nonneg_of_mul_nonneg_right hsq (sub_pos.mpr hlt)
  rw [o.proxDisplacement_eq ha, o.proxDisplacement_eq hb]
  change ‖x-u‖ ≤ ‖x-v‖
  rw [norm_sub_rev x u, norm_sub_rev x v]
  nlinarith only [hd, norm_nonneg (u-x), norm_nonneg (v-x)]

theorem proxDisplacement_le_of_support (o : ProxObjective H F) {a : ℝ} (ha : 0 < a)
    {x g : E} (hx : x ∈ H) (hg : RelativeSupport H F x g) : o.proxDisplacement a x ≤ a*‖g‖ := by
  have h := o.orbit_from_initial_support ha hx hg 1
  rw [o.proxDisplacement_eq ha, norm_sub_rev]
  simpa [orbit_succ] using h

theorem proxDisplacement_le_slope (o : ProxObjective H F) {a : ℝ} (ha : 0 < a)
    {x g : E} (hx : x ∈ H) (hg : RelativeSupport H F x g) :
    o.proxDisplacement a x ≤ a * supportSlope H F x := by
  obtain ⟨g', hg', hnorm⟩ := hg.slope_attained
  rw [hnorm]
  exact o.proxDisplacement_le_of_support ha hx hg'

/-- Short-step displacement at the endpoint of a K-step canonical orbit
is controlled by the long Kη-step residual at its start. -/
theorem short_residual_at_orbit (o : ProxObjective H F) {η : ℝ} (hη : 0 < η) {x : E} (hx : x ∈ H)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    o.proxDisplacement (m*η) (o.orbit η hη x k) ≤
      (3*m/k)*o.proxDisplacement (k*η) x := by
  let q := o.orbit η hη x
  have hr := o.orbit_run hη hx k
  have he := o.orbit_est hη hx hk
  have hlast : RelativeSupport H F (q k) (η⁻¹ • (q (k-1)-q k)) := by
    simpa only [Nat.sub_add_cancel hk, q] using hr.step_support hη (show k-1 < k by omega)
  have h1 := o.proxDisplacement_le_slope (mul_pos (Nat.cast_pos.mpr hm) hη)
    (hr.feasible _ le_rfl) hlast
  have h2 := mul_le_mul_of_nonneg_left he.2.2 (show 0 ≤ (m:ℝ)*η by positivity)
  refine h1.trans (h2.trans_eq ?_)
  rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hk) hη)]
  field_simp

/-- Compare two hypotheses using the scalar residual's Lipschitz property. -/
theorem proxDisplacement_le_add_dist (o : ProxObjective H F) {a : ℝ} (ha : 0 < a)
    (v w : E) : o.proxDisplacement a v ≤ o.proxDisplacement a w + ‖v-w‖ := by
  have h := (le_abs_self _).trans ((o.proxDisplacement_lipschitz ha).norm_sub_le v w)
  simp only [NNReal.coe_one, one_mul] at h
  linarith only [h]

/-- The exact 36-lookback inequality. A perturbation of the endpoint by e
costs e; before normalization the long residual coefficient is 1/12. -/
theorem residual_lookback36 (o : ProxObjective H F) {η : ℝ} (hη : 0 < η)
    {x : E} (hx : x ∈ H) (v : E) {k : ℕ} (hk : 0 < k) :
    o.proxDisplacement (k*η) v ≤ ‖v-o.orbit η hη x (36*k)‖ +
      o.proxDisplacement (((36*k:ℕ):ℝ)*η) x / 12 := by
  have h := o.short_residual_at_orbit hη hx (k := 36*k) (by omega) hk
  have hrat : 3*(k:ℝ)/(36*k:ℕ) = 1/12 := by push_cast; field_simp; norm_num
  rw [hrat] at h
  linarith only [o.proxDisplacement_le_add_dist (mul_pos (Nat.cast_pos.mpr hk) hη) v
    (o.orbit η hη x (36*k)), h]

end ProxObjective
end LastIterate
