module

public import LastIterate.DeterministicProx
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Displacement and slope on an exact proximal orbit (Lemma `orbit:est`)

The short orbit and the long proximal point are given only by their constrained
argmin properties. The relative support and contraction inequalities are derived
from `proximal_three_point`. The terminal estimate splits at `k / 2`, as in
the manuscript, with a separate singleton case. An independent stronger
weighted prefix energy is recorded but is not used by the manuscript proof.
-/

public section

namespace LastIterate

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Set E} {F : E → ℝ} {η : ℝ} {W : ℕ → E} {k : ℕ}

/-- Relative support: the affine lower bound is tested only on the domain. -/
@[expose] def RelativeSupport (H : Set E) (F : E → ℝ) (x g : E) : Prop :=
  ∀ v ∈ H, F x + ⟪g, v - x⟫ ≤ F v

/-- Infimum norm of relative supports; at points with a support this is a
minimum in a proper space, in particular in every Euclidean space. -/
@[expose] noncomputable def supportSlope (H : Set E) (F : E → ℝ) (x : E) : ℝ :=
  Metric.infDist 0 {g | RelativeSupport H F x g}

theorem RelativeSupport.slope_le {x g : E} (hg : RelativeSupport H F x g) :
    supportSlope H F x ≤ ‖g‖ := by
  simpa [supportSlope] using (Metric.infDist_le_dist_of_mem (x := (0 : E))
    (s := {g | RelativeSupport H F x g}) hg)

theorem RelativeSupport.slope_attained [ProperSpace E] {x g : E} (hg : RelativeSupport H F x g) :
    ∃ v, RelativeSupport H F x v ∧ supportSlope H F x = ‖v‖ := by
  have he : {g | RelativeSupport H F x g} =
      ⋂ v : H, {g : E | F x + ⟪g, (v : E) - x⟫ ≤ F v} := by
    ext a
    simp [RelativeSupport]
  have hc : IsClosed {g | RelativeSupport H F x g} := by
    rw [he]
    exact isClosed_iInter fun _ ↦ isClosed_le
      (continuous_const.add (continuous_id.inner continuous_const)) continuous_const
  obtain ⟨v, hv, hd⟩ := hc.exists_infDist_eq_dist ⟨g, hg⟩ 0
  exact ⟨v, hv, by simpa [supportSlope] using hd⟩

/-- The normalized residual is a constrained support, also at boundary points. -/
theorem exact_prox_support {p x : E} (hη : 0 < η) (hx : x ∈ H) (hc : ConvexOn ℝ H F)
    (hm : IsMinOn (fun v ↦ F v + ‖v - p‖ ^ 2 / (2 * η)) H x) :
    RelativeSupport H F x (η⁻¹ • (p - x)) := by
  intro v hv
  have hs := proximal_three_point hη hx hv hc hm
  rw [show p - v = (p - x) - (v - x) by abel, norm_sub_sq_real,
    norm_sub_rev x v, norm_sub_rev x p] at hs
  have hinner : ⟪p - x, v - x⟫ / η ≤ F v - F x :=
    (div_le_iff₀ hη).mpr (by linarith only [hs])
  rw [real_inner_smul_left, ← div_eq_inv_mul]
  linarith only [hinner]

/-- Nonexpansiveness, derived by adding the two support inequalities. The
input points need not belong to the feasible set. -/
theorem prox_support_contraction {p q a b : E} (hη : 0 < η) (ha : a ∈ H) (hb : b ∈ H)
    (hpa : RelativeSupport H F a (η⁻¹ • (p - a)))
    (hqb : RelativeSupport H F b (η⁻¹ • (q - b))) : ‖a - b‖ ≤ ‖p - q‖ := by
  have h₁ := hpa b hb
  have h₂ := hqb a ha
  rw [real_inner_smul_left, ← div_eq_inv_mul, show b - a = -(a - b) by abel, inner_neg_right] at h₁
  rw [real_inner_smul_left, ← div_eq_inv_mul] at h₂
  have hp : -⟪p - a, a - b⟫ ≤ (F b - F a) * η :=
    (div_le_iff₀ hη).mp (by linarith only [h₁])
  have hq : ⟪q - b, a - b⟫ ≤ (F a - F b) * η :=
    (div_le_iff₀ hη).mp (by linarith only [h₂])
  have hid : ⟪p - q, a - b⟫ = ⟪p - a, a - b⟫ - ⟪q - b, a - b⟫ + ‖a - b‖^2 := by
    conv_lhs => rw [show p - q = ((p - a) - (q - b)) + (a - b) by abel]
    rw [inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
  by_contra! hbad
  have hpos := lt_of_le_of_lt (norm_nonneg (p - q)) hbad
  have hlt := mul_lt_mul_of_pos_right hbad hpos
  linarith only [hp, hq, hid, real_inner_le_norm (p - q) (a - b), hlt]

namespace ExactProximalRun

theorem step_support (h : ExactProximalRun H F W η k) (hη : 0 < η) {i : ℕ} (hi : i < k) :
    RelativeSupport H F (W (i + 1)) (η⁻¹ • (W i - W (i + 1))) :=
  exact_prox_support hη (h.feasible _ hi) h.convex (h.minimizes _ hi)

theorem step_lengths_antitone (h : ExactProximalRun H F W η k) (hη : 0 < η)
    {i j : ℕ} (hij : i ≤ j) (hj : j < k) :
    ‖W (j + 1) - W j‖ ≤ ‖W (i + 1) - W i‖ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (prox_support_contraction hη (h.feasible _ hj) (h.feasible _ hj.le)
      (h.step_support hη hj) (h.step_support hη (by omega))).trans (ih (by omega))

/-- Relative to an arbitrary support at `y`, each step expands the distance
to `y` by at most `η‖g‖`. This does not require a second orbit. -/
theorem motion_from_support (h : ExactProximalRun H F W η k) (hη : 0 < η)
    {y g : E} (hy : y ∈ H) (hg : RelativeSupport H F y g) {i : ℕ} (hi : i ≤ k) :
    ‖W i - y‖ ≤ ‖W 0 - y‖ + (i : ℝ) * (η * ‖g‖) := by
  have hshift : RelativeSupport H F y (η⁻¹ • ((y + η • g) - y)) := by
    simpa [smul_smul, hη.ne'] using hg
  induction i with
  | zero => simp
  | succ i ih =>
    have hd := prox_support_contraction hη (h.feasible _ hi) hy (h.step_support hη hi) hshift
    have ht := norm_sub_le_norm_sub_add_norm_sub (W i) y (y + η • g)
    rw [norm_sub_rev y (y + η • g), add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη.le] at ht
    rw [Nat.cast_succ]
    linarith only [hd, ht, ih (Nat.le_of_succ_le hi)]

/-- Weighted prefix energy. The same terminal squared step can be charged to
every prior decrement, since exact proximal step lengths decrease. -/
theorem terminal_step_energy (h : ExactProximalRun H F W η k) (hη : 0 < η)
    (hk : 0 < k) {y : E} (hy : y ∈ H) {i : ℕ} (hi : i ≤ k) :
    (i : ℝ)^2 * ‖W k - W (k - 1)‖^2 + 2 * i * η * (F (W i) - F y) + ‖W i - y‖^2 ≤
      ‖W 0 - y‖^2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hl := h.step_lengths_antitone hη (by omega : i ≤ k - 1) (by omega : k - 1 < k)
    rw [show k - 1 + 1 = k by omega] at hl
    have hl₂ := pow_le_pow_left₀ (norm_nonneg _) hl 2
    have hdec := (div_le_iff₀ hη).mp (h.decrement hη hi)
    have hw := mul_le_mul_of_nonneg_left (hl₂.trans hdec) (by positivity : 0 ≤ 2 * (i : ℝ))
    have hs := proximal_three_point hη (h.feasible _ hi) hy h.convex (h.minimizes _ hi)
    rw [Nat.cast_succ]
    linarith only [hw, hs, hl₂, ih (Nat.le_of_succ_le hi)]

/-- The sum of the intervening decreases used between the midpoint and the
endpoint in the manuscript. No horizon after `k` is constrained. -/
theorem terminal_tail_energy (h : ExactProximalRun H F W η k) (hη : 0 < η)
    {j : ℕ} (hj : j ≤ k) :
    ((k - j : ℕ) : ℝ) * ‖W k - W (k - 1)‖^2 ≤ η * (F (W j) - F (W k)) := by
  have hsegment (m : ℕ) (hm : j + m ≤ k) :
      (m : ℝ) * ‖W k - W (k - 1)‖^2 ≤ η * (F (W j) - F (W (j + m))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hle := h.step_lengths_antitone hη (by omega : j + m ≤ k - 1) (by omega : k - 1 < k)
      rw [show k - 1 + 1 = k by omega] at hle
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hdec := (div_le_iff₀ hη).mp (h.decrement hη (by omega : j + m < k))
      rw [Nat.cast_succ, Nat.add_succ]
      linarith only [hsq, hdec, ih (by omega)]
  simpa only [Nat.add_sub_of_le hj] using hsegment (k - j) (by omega)

/-- Midpoint assembly after the long-comparator distance has been proved.
The complete argmin and canonical statements below discharge `hdist`. -/
theorem orbit_est_of_long_prox_motion (h : ExactProximalRun H F W η k) (hη : 0 < η) (hk : 0 < k)
    {y : E} (hy : y ∈ H)
    (hylong : IsMinOn (fun v ↦ F v + ‖v - W 0‖^2 / (2 * ((k : ℝ) * η))) H y)
    (hdist : ∀ i ≤ k, ‖W i - y‖ ≤ 2 * ‖W 0 - y‖) :
    (∀ i ≤ k, ‖W i - W 0‖ ≤ 3 * ‖W 0 - y‖) ∧
    ‖W k - W (k - 1)‖ ≤ 3 * ‖W 0 - y‖ / k ∧
    supportSlope H F (W k) ≤ 3 * ‖W 0 - y‖ / ((k : ℝ) * η) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hκη := mul_pos hk' hη
  let g := ((k : ℝ) * η)⁻¹ • (W 0 - y)
  have hg : RelativeSupport H F y g := exact_prox_support hκη hy h.convex hylong
  have hsupport := hg (W k) (h.feasible _ le_rfl)
  rw [real_inner_smul_left, ← div_eq_inv_mul] at hsupport
  have hinner : ⟪W 0 - y, W k - y⟫ ≤ (F (W k) - F y) * ((k : ℝ) * η) :=
    (div_le_iff₀ hκη).mp (by linarith only [hsupport])
  have hlast : ‖W k - W (k - 1)‖ ≤ 3 * ‖W 0 - y‖ / k := by
    by_cases hone : k = 1
    · subst k
      have hs : RelativeSupport H F y (η⁻¹ • (W 0 - y)) := by simpa [g] using hg
      have hh := prox_support_contraction hη (h.feasible 1 le_rfl) hy
        (h.step_support hη (by decide : 0 < 1)) hs
      have he : W 1 = y := sub_eq_zero.mp (by simpa using hh)
      simp only [Nat.cast_one, div_one, Nat.sub_self, he, norm_sub_rev y (W 0)]
      linarith only [norm_nonneg (W 0 - y)]
    · let j := k / 2
      have hj : 0 < j := by dsimp [j]; omega
      have hjk : j ≤ k := by dsimp [j]; omega
      have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
      have h3 : (k : ℝ) ≤ 3 * (j : ℝ) := by
        exact_mod_cast (show k ≤ 3 * j by dsimp [j]; omega)
      have h2 : (k : ℝ) ≤ 2 * ((k : ℝ) - j) := by
        have he : 2 * (j : ℝ) ≤ k := by exact_mod_cast (show 2 * j ≤ k by dsimp [j]; omega)
        linarith only [he]
      have hr : ExactProximalRun H F W η j := ⟨h.convex, fun i hi ↦ h.feasible i (hi.trans hjk),
        fun i hi ↦ h.minimizes i (hi.trans_le hjk)⟩
      have hpre' := (le_div_iff₀ (by positivity)).mp (hr.last_iterate_le hη hj hy)
      have hpre : η * (F (W j) - F y) ≤ ‖W 0-y‖^2 / (2 * j) := by
        apply (le_div_iff₀ (by positivity)).mpr
        linarith only [hpre']
      have hneg := neg_abs_le ⟪W 0 - y, W k - y⟫
      have hcauchy := abs_real_inner_le_norm (W 0 - y) (W k - y)
      have hd := mul_le_mul_of_nonneg_left (hdist k le_rfl) (norm_nonneg (W 0 - y))
      have hgap : η * (F y - F (W k)) ≤ 2 * ‖W 0 - y‖^2 / k := by
        apply (le_div_iff₀ hk').mpr
        linarith only [hinner, hneg, hcauchy, hd]
      have hratio : ‖W 0-y‖^2 / (2 * j) ≤ 3 * ‖W 0-y‖^2 / (2 * k) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖W 0 - y‖)]
      have htail := h.terminal_tail_energy hη hjk
      rw [Nat.cast_sub hjk] at htail
      have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖W k - W (k - 1)‖)
      have hnorm : (k : ℝ) * ‖W k - W (k - 1)‖^2 ≤ 7 * ‖W 0 - y‖^2 / k := by
        have he : 2 * (3 * ‖W 0-y‖^2 / (2 * (k : ℝ)) + 2 * ‖W 0-y‖^2 / k) =
            7 * ‖W 0-y‖^2 / k := by ring
        linarith only [htail, hmul, hpre.trans hratio, hgap, he]
      have henergy := (le_div_iff₀ hk').mp hnorm
      apply (le_div_iff₀ hk').mpr
      nlinarith only [henergy, norm_nonneg (W 0 - y), sq_nonneg ‖W 0 - y‖,
        mul_nonneg hk'.le (norm_nonneg (W k - W (k - 1)))]
  refine ⟨fun i hi ↦ ?_, hlast, ?_⟩
  · have ht := norm_sub_le_norm_sub_add_norm_sub (W i) y (W 0)
    rw [norm_sub_rev y (W 0)] at ht
    linarith only [ht, hdist i hi]
  · have hs := h.step_support hη (by omega : k - 1 < k)
    rw [show k - 1 + 1 = k by omega] at hs
    have hh := hs.slope_le
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le),
      norm_sub_rev (W (k - 1)) (W k), ← div_eq_inv_mul] at hh
    exact hh.trans (by simpa only [div_div] using div_le_div_of_nonneg_right hlast hη.le)

/-- Manuscript Lemma `orbit:est` for arbitrary exact proximal choices. Here
`y` is the single long prox, so `‖W 0-y‖` is exactly the manuscript's `r`.
No contraction, motion, slope or energy bound is assumed. -/
theorem orbit_est (h : ExactProximalRun H F W η k) (hη : 0 < η) (hk : 0 < k)
    {y : E} (hy : y ∈ H)
    (hylong : IsMinOn (fun v ↦ F v + ‖v - W 0‖^2 / (2 * ((k : ℝ) * η))) H y) :
    (∀ i ≤ k, ‖W i - W 0‖ ≤ 3 * ‖W 0 - y‖) ∧
    ‖W k - W (k - 1)‖ ≤ 3 * ‖W 0 - y‖ / k ∧
    supportSlope H F (W k) ≤ 3 * ‖W 0 - y‖ / ((k : ℝ) * η) := by
  apply h.orbit_est_of_long_prox_motion hη hk hy hylong
  intro i hi
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hκη := mul_pos hk' hη
  let g := ((k : ℝ) * η)⁻¹ • (W 0 - y)
  have hg : RelativeSupport H F y g := exact_prox_support hκη hy h.convex hylong
  have hgn : ‖g‖ = ‖W 0 - y‖ / ((k : ℝ) * η) := by
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκη.le), div_eq_inv_mul]
  have hh := h.motion_from_support hη hy hg hi
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ k)
    (mul_nonneg hη.le (norm_nonneg g))
  have hcancel : (k : ℝ) * (η * ‖g‖) = ‖W 0 - y‖ := by rw [hgn]; field_simp
  linarith only [hh, ht, hcancel]

end ExactProximalRun

end LastIterate
