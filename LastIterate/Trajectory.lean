module

public import LastIterate.OneStep
import Mathlib.Tactic.FieldSimp

/-! Pathwise consequences of (step). No restriction to model-generated paths. -/

public section
namespace LastIterate
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

/-- Index `i` is the old iterate (zero based); `L i` is the fresh loss for
the step from `i` to `i+1`. Only indices strictly below `n` are tested. -/
@[expose] def HasSteps (H : Set E) (W : ℕ → E) (L : ℕ → E → ℝ) (η G : ℝ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ u ∈ H, 2 * η * (L i (W i) - L i u) ≤
    ‖W i - u‖ ^ 2 - ‖W (i+1) - u‖ ^ 2 + η ^ 2 * G ^ 2

variable {H : Set E} {W : ℕ → E} {L : ℕ → E → ℝ} {η G : ℝ} {n : ℕ}

/-- The simultaneous event in `models` supplies precisely `HasSteps`.
No independence of the comparison hypothesis is needed. -/
theorem modelSteps_ae [InnerProductSpace ℝ E] {Ω Z : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hη : 0 < η) (w : ℕ → Ω → E) (z : ℕ → Ω → Z)
    (loss : E → Z → ℝ) (m : ℕ → Ω → E → ℝ)
    (hm : ∀ i < n, ∀ᵐ ω ∂μ, ProximalModelStep H η G (w i ω) (w (i+1) ω)
      (m i ω) (fun v ↦ loss v (z i ω))) :
    ∀ᵐ ω ∂μ, HasSteps H (fun i ↦ w i ω) (fun i v ↦ loss v (z i ω)) η G n := by
  have hall := one_step_ae (n := n) hη w (fun i ↦ z i.val) loss (fun i ↦ m i.val)
    (fun i ↦ hm i.val i.isLt)
  filter_upwards [hall] with ω hω
  intro i hi u hu
  exact hω ⟨i, hi⟩ u hu

/-- TeX after (step): take the old iterate itself as the comparator. -/
theorem HasSteps.motion (hs : HasSteps H W L η G n) (hη : 0 ≤ η) (hG : 0 ≤ G)
    {i : ℕ} (hi : i < n) (hw : W i ∈ H) : ‖W (i+1) - W i‖ ≤ η * G := by
  have hh := hs i hi _ hw
  simp only [sub_self, mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub] at hh
  nlinarith [sq_nonneg (‖W (i+1) - W i‖ - η*G), mul_nonneg hη hG,
    norm_nonneg (W (i+1) - W i), mul_self_nonneg (η*G)]

theorem HasSteps.from_start (hs : HasSteps H W L η G n) (hη : 0 ≤ η) (hG : 0 ≤ G)
    (hw : ∀ i < n, W i ∈ H) {t : ℕ} (ht : t ≤ n) : ‖W t - W 0‖ ≤ t * (η*G) := by
  induction t with
  | zero => simp
  | succ i ih =>
    have hi : i < n := ht
    calc
      ‖W (i+1) - W 0‖ ≤ ‖W (i+1) - W i‖ + ‖W i - W 0‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ η*G + (i : ℝ)*(η*G) := add_le_add (hs.motion hη hG hi (hw i hi)) (ih hi.le)
      _ = _ := by push_cast; ring

/-- Eq. `eq:deterministic-risk-bound`, with an explicit initial excess.
The population-risk module supplies the initial risk and Lipschitz estimates. -/
theorem HasSteps.excess_cap (hs : HasSteps H W L η G n) (hη : 0 ≤ η) (hG : 0 ≤ G)
    (hw : ∀ i ≤ n, W i ∈ H) {F : E → ℝ} {Fstar D : ℝ}
    (hlip : ∀ x ∈ H, ∀ y ∈ H, |F x - F y| ≤ G * ‖x-y‖)
    (hinit : F (W 0) - Fstar ≤ D*G) {t : ℕ} (ht : t ≤ n) :
    F (W t) - Fstar ≤ D*G + t*η*G^2 := by
  have h := (le_abs_self _).trans (hlip _ (hw t ht) _ (hw 0 (Nat.zero_le _)))
  have hd := mul_le_mul_of_nonneg_left (hs.from_start hη hG (fun i hi ↦ hw i hi.le) ht) hG
  linarith only [h, hinit, hd]

/-- Telescope on any subinterval, retaining the nonpositive final-distance term. -/
theorem HasSteps.telescope (hs : HasSteps H W L η G n) {u : E} (hu : u ∈ H)
    {a k : ℕ} (h : a+k ≤ n) :
    2*η * (∑ i ∈ Finset.range k, (L (a+i) (W (a+i)) - L (a+i) u)) ≤
      ‖W a-u‖^2 - ‖W (a+k)-u‖^2 + k*η^2*G^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : a+k < n := by omega
    have prev := ih hk.le
    have step := hs (a+k) hk u hu
    rw [Finset.sum_range_succ, mul_add, Nat.cast_succ, ← Nat.add_assoc]
    linarith only [prev, step]

/-- Exact observed-loss coefficient in `eq:average-observed-loss`. -/
theorem HasSteps.average_observed (hs : HasSteps H W L η G n) {u : E} (hu : u ∈ H)
    (hη : 0 < η) (hn : 0 < n) {D : ℝ} (hD : ‖W 0-u‖ ≤ D) :
    (∑ i ∈ Finset.range n, (L i (W i) - L i u)) / n ≤ D^2 / (2*n*η) + η*G^2/2 := by
  have hh := hs.telescope hu (a := 0) (k := n) (by omega)
  simp only [Nat.zero_add] at hh
  have hd2 : ‖W 0-u‖^2 ≤ D^2 := by gcongr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp [show (n : ℝ) ≠ 0 from hn'.ne', hη.ne']
  nlinarith only [hh, hd2, sq_nonneg ‖W n-u‖]

end LastIterate
