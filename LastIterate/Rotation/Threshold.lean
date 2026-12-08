module

public import LastIterate.Rotation.Maps
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! # Threshold sum for a cycle of scalar expanding maps -/
public section
namespace LastIterate.Rotation
open Finset Fin.NatCast
open scoped BigOperators
variable {n : ℕ} [NeZero n]

theorem sum_shift (g : Fin n → ℝ) : ∑ i, g (i+1) = ∑ i, g i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) g

/-- Telescoping consecutive blocks above the threshold. On an interior
edge the positive-part difference equals the original edge difference;
on an exit edge it bounds it from above. The whole-cycle sum is zero. -/
theorem sum_above_edge_nonpos (c : Fin n → ℝ) (s : ℝ) :
    ∑ i ∈ univ.filter (fun i ↦ s ≤ c i), (c (i+1)-c i) ≤ 0 := by
  classical
  rw [sum_filter]
  calc
    _ ≤ ∑ i, (max (c (i+1)-s) 0 - max (c i-s) 0) := by
      apply sum_le_sum
      intro i _
      by_cases hi : s ≤ c i
      · simp only [hi, ite_true, max_eq_left (sub_nonneg.mpr hi)]
        linarith [le_max_left (c (i+1)-s) 0]
      · simp only [hi, ite_false, max_eq_right (sub_nonpos.mpr (le_of_not_ge hi))]
        linarith [le_max_right (c (i+1)-s) 0]
    _ = 0 := by rw [sum_sub_distrib, sum_shift (fun i ↦ max (c i-s) 0), sub_self]

/-- The positive case of the threshold argument. Tracing the actual
orbit from c₀, rather than a periodic orbit, bounds the full cyclic sum. -/
theorem sum_full_orbit {δ : ℝ} (hδ : 0 ≤ δ) {B : Fin n → ℝ → ℝ}
    (hB : ∀ i, Expands δ (B i)) {c : Fin n → ℝ} (hnext : ∀ i, c (i+1) ≤ B i (c i)) :
    ∑ i, (B i (c i)-c (i+1)) ≤ round B 0 (c 0) - c 0 := by
  let v (k : ℕ) := forward B 0 k (c 0)
  have hstep (k : ℕ) : v (k+1)=B (k : Fin n) (v k) := by simp [v,forward]
  have hv (k : ℕ) : c (k : Fin n) ≤ v k := by
    induction k with
    | zero => simp [v,forward]
    | succ k ih =>
      rw [Nat.cast_succ,hstep]
      exact (hnext _).trans ((hB _).mono hδ ih)
  have ht (k : ℕ) : ∑ l ∈ range k, (B (l : Fin n) (c (l : Fin n))-c (l : Fin n)) ≤
      v k - c 0 := by
    induction k with
    | zero => simp [v,forward]
    | succ k ih =>
      rw [sum_range_succ, hstep]
      have := (hB (k : Fin n)).displacement_mono hδ (hv k)
      dsimp at this
      linarith
  calc
    _ = ∑ i, (B i (c i)-c i) := by simp only [sum_sub_distrib, sum_shift]
    _ = ∑ l ∈ range n, (B (l : Fin n) (c (l : Fin n))-c (l : Fin n)) := by
      simpa using Fin.sum_univ_eq_sum_range (fun l ↦ B (l : Fin n) (c (l : Fin n))-c (l : Fin n)) n
    _ ≤ _ := ht n

/-- Eq. scalar-rotation-threshold, with an actual finite cycle and its
forward compositions. No root, periodicity, or threshold bound is assumed. -/
theorem scalar_rotation_threshold {δ : ℝ} (hδ : 0 < δ) {B : Fin n → ℝ → ℝ}
    (hc : ∀ i, Continuous (B i)) (hB : ∀ i, Expands δ (B i)) (w s : ℝ) :
    ∑ i ∈ univ.filter (fun i ↦ round B i s ≤ w), (B i s - s) ≤ max (w-s) 0 := by
  classical
  let b := w-s
  have hR (i : Fin n) := expands_round hδ.le hB i
  choose c hroot _ using fun i ↦
    (hR i).existsUnique_root hδ (continuous_forward B hc i n) b
  have hmono (i : Fin n) := (hR i).strict_displacement hδ
  have hS (i : Fin n) : round B i s ≤ w ↔ s ≤ c i := by
    rw [← (hmono i).le_iff_le (a := s) (b := c i), hroot]
    dsimp [b]
    constructor <;> intro h <;> linarith
  let S := univ.filter (fun i ↦ s ≤ c i)
  have hcomp (i : Fin n) : round B (i+1) (B i (c i)) - B i (c i) =
      B i (c i+b) - B i (c i) := by
    rw [round_conjugacy]
    congr 2
    linarith [hroot i]
  have hsum : ∑ i ∈ S, (B i s-s) ≤ ∑ i ∈ S, (B i (c i)-c (i+1)) := by
    have h1 : ∑ i ∈ S, (B i s-s) ≤ ∑ i ∈ S, (B i (c i)-c i) := by
      apply sum_le_sum
      intro i hi
      exact (hB i).displacement_mono hδ.le (mem_filter.mp hi).2
    have h2 : ∑ i ∈ S, (c (i+1)-c i) ≤ 0 := sum_above_edge_nonpos c s
    simp only [sum_sub_distrib] at *
    linarith
  simp_rw [hS]
  change ∑ i ∈ S, (B i s - s) ≤ max b 0
  by_cases hb : b ≤ 0
  · rw [max_eq_right hb]
    apply hsum.trans
    apply sum_nonpos
    intro i _
    have hi := (hB i).noncontract hδ.le (show c i+b ≤ c i by linarith)
    apply sub_nonpos.mpr ((hmono (i+1)).le_iff_le.mp ?_)
    rw [hcomp, hroot]
    linarith
  · have hb' := le_of_not_ge hb
    rw [max_eq_left hb']
    have hnext (i : Fin n) : c (i+1) ≤ B i (c i) := by
      have hi := (hB i).noncontract hδ.le (show c i ≤ c i+b by linarith)
      apply (hmono (i+1)).le_iff_le.mp
      rw [hcomp, hroot]
      linarith
    exact hsum.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ ↦ sub_nonneg.mpr (hnext i))).trans
      ((sum_full_orbit hδ.le hB hnext).trans_eq (hroot 0)))

end LastIterate.Rotation
