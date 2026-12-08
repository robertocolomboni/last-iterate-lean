module

public import LastIterate.OneStep
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LeftRightNhds

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.







 -/

public section

namespace LastIterate

open Filter Set
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The deterministic exact update on a finite horizon. Beyond `n` the path
is arbitrary. The objective need only be convex on the feasible set. -/
structure ExactProximalRun (H : Set E) (L : E → ℝ) (W : ℕ → E) (η : ℝ) (n : ℕ) : Prop where
  convex : ConvexOn ℝ H L
  feasible : ∀ t ≤ n, W t ∈ H
  minimizes : ∀ t < n, IsMinOn (fun v ↦ L v + ‖v - W t‖ ^ 2 / (2 * η)) H (W (t + 1))

namespace ExactProximalRun

variable {H : Set E} {L : E → ℝ} {W : ℕ → E} {η : ℝ} {n : ℕ}

/-- The support inequality with the previous iterate as comparator yields
the full `1/η` decrement, twice the bound from plain objective comparison. -/
theorem decrement (h : ExactProximalRun H L W η n) (hη : 0 < η) {t : ℕ} (ht : t < n) :
    ‖W (t + 1) - W t‖ ^ 2 / η ≤ L (W t) - L (W (t + 1)) := by
  have hs := proximal_three_point hη (h.feasible (t + 1) ht) (h.feasible t ht.le)
    h.convex (h.minimizes t ht)
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub] at hs
  apply (div_le_iff₀ hη).mpr
  linarith only [hs]

/-- Loss values decrease along the finite run. -/
theorem values_antitone (h : ExactProximalRun H L W η n) (hη : 0 < η)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : L (W j) ≤ L (W i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hd := h.decrement hη (by omega : j < n)
    have hnn := div_nonneg (sq_nonneg ‖W (j + 1) - W j‖) hη.le
    linarith only [ih (by omega), hd, hnn]

/-- Telescope the support inequalities, retaining both the final distance
and the sum of squared movements. -/
theorem telescope (h : ExactProximalRun H L W η n) (hη : 0 < η)
    {u : E} (hu : u ∈ H) {k : ℕ} (hk : k ≤ n) :
    ∑ t ∈ Finset.range k, (2 * η * (L (W (t + 1)) - L u) + ‖W (t + 1) - W t‖ ^ 2) ≤
      ‖W 0 - u‖ ^ 2 - ‖W k - u‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := proximal_three_point hη (h.feasible (k + 1) hk) hu h.convex (h.minimizes k hk)
    rw [Finset.sum_range_succ]
    linarith only [hs, ih (Nat.le_of_succ_le hk)]

/-- Last iterate versus any feasible comparator, for a positive horizon. -/
theorem last_iterate_le (h : ExactProximalRun H L W η n) (hη : 0 < η)
    (hn : 0 < n) {u : E} (hu : u ∈ H) :
    L (W n) - L u ≤ ‖W 0 - u‖ ^ 2 / (2 * (n : ℝ) * η) := by
  have hlo : (∑ _t ∈ Finset.range n, 2 * η * (L (W n) - L u)) ≤
      ∑ t ∈ Finset.range n, (2 * η * (L (W (t + 1)) - L u) + ‖W (t + 1) - W t‖ ^ 2) := by
    apply Finset.sum_le_sum
    intro t ht
    have hval := h.values_antitone hη (Nat.succ_le_of_lt (Finset.mem_range.mp ht)) le_rfl
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hval _) (by positivity)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have hsum := hlo.trans (h.telescope hη hu le_rfl)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ) * η)).mpr
  linarith only [hsum, sq_nonneg ‖W n - u‖]

/-- The two rates for a comparator within radius `D`. Neither a diameter
bound nor uniqueness of an optimizer is required. -/
theorem last_iterate_le_min_of_dist (h : ExactProximalRun H L W η n) (hη : 0 < η)
    (hn : 0 < n) {u : E} (hu : u ∈ H) {D G : ℝ} (hG : 0 ≤ G)
    (hlip : ∀ x ∈ H, ∀ y ∈ H, |L x - L y| ≤ G * ‖x - y‖)
    (hD : ‖W 0 - u‖ ≤ D) :
    L (W n) - L u ≤ min (D * G) (D ^ 2 / (2 * (n : ℝ) * η)) := by
  apply le_min
  · have hval := h.values_antitone hη (Nat.zero_le n) le_rfl
    have hinit := (le_abs_self _).trans (hlip (W 0) (h.feasible 0 (Nat.zero_le _)) u hu)
    calc
      L (W n) - L u ≤ G * ‖W 0 - u‖ := (sub_le_sub_right hval _).trans hinit
      _ ≤ D * G := by simpa only [mul_comm D G] using mul_le_mul_of_nonneg_left hD hG
  · exact (h.last_iterate_le hη hn hu).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hD 2) (by positivity))

/-- Manuscript's deterministic bound, with `D` defined by an infimum as
in the problem setup. Approximate nearest minimizers suffice even if the
infimum distance is not attained. -/
theorem last_iterate_le_min (h : ExactProximalRun H L W η n) (hη : 0 < η)
    (hn : 0 < n) {u : E} (hu : u ∈ H) (hmin : IsMinOn L H u) {D G : ℝ} (hG : 0 ≤ G)
    (hlip : ∀ x ∈ H, ∀ y ∈ H, |L x - L y| ≤ G * ‖x - y‖)
    (hD : Metric.infDist (W 0) {v | v ∈ H ∧ IsMinOn L H v} ≤ D) :
    L (W n) - L u ≤ min (D * G) (D ^ 2 / (2 * (n : ℝ) * η)) := by
  let S := {v | v ∈ H ∧ IsMinOn L H v}
  have hne : S.Nonempty := ⟨u, hu, hmin⟩
  have hcont : Continuous (fun r : ℝ ↦ min (r * G) (r ^ 2 / (2 * (n : ℝ) * η))) :=
    (continuous_id.mul continuous_const).min ((continuous_id.pow 2).div_const _)
  apply ge_of_tendsto (x := 𝓝[>] D) hcont.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨v, hv, hvdist⟩ := (Metric.infDist_lt_iff hne).mp (hD.trans_lt hr)
  have hvmin : v ∈ H ∧ IsMinOn L H v := hv
  have hval : L v = L u := le_antisymm (isMinOn_iff.mp hvmin.2 _ hu)
    (isMinOn_iff.mp hmin _ hvmin.1)
  rw [← hval]
  exact h.last_iterate_le_min_of_dist hη hn hvmin.1 hG hlip (by simpa [dist_eq_norm] using hvdist.le)

end ExactProximalRun

end LastIterate
