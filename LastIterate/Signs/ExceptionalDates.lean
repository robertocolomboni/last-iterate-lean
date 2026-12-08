module

public import LastIterate.Signs.DateGeometry

/-! # Charging exceptional dates to their earlier normalized row -/
public section
namespace LastIterate.Signs

open scoped BigOperators

variable {r : ℕ}

@[expose] noncomputable def chargedDates (L : ℝ) (u : Fin r → ℝ) (i : Fin r) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun j ↦ i < j ∧ L^(j.val-i.val) < u i)

/-- Index j is exceptional when any earlier row exceeds L to the separation.
Since Q=L^4 this is the source's Q^((j-i)/4). -/
@[expose] noncomputable def exceptionalDates (L : ℝ) (u : Fin r → ℝ) : Finset (Fin r) := by
  classical
  exact Finset.univ.biUnion (chargedDates L u)

theorem mem_exceptionalDates {L : ℝ} {u : Fin r → ℝ} {j : Fin r} :
    j ∈ exceptionalDates L u ↔ ∃ i : Fin r, i < j ∧ L^(j.val-i.val) < u i := by
  classical
  simp [exceptionalDates, chargedDates]

/-- The size of the union of exceptional dates times log L is at most the
source potential sum. Fix an earlier row and use its last exceptional date
to bound all indices charged to it. -/
theorem exceptionalDates_charge {L : ℝ} (hL : 1 < L) (u : Fin r → ℝ) :
    ((exceptionalDates L u).card:ℝ)*Real.log L ≤ ∑ i, Real.log (max 1 (u i)) := by
  classical
  have hl := Real.log_pos hL
  have hf (i : Fin r) : ((chargedDates L u i).card:ℝ)*Real.log L ≤ Real.log (max 1 (u i)) := by
    let T := chargedDates L u i
    by_cases hT : T.Nonempty
    · let b := T.max' hT
      have hbj : i < b ∧ L^(b.val-i.val) < u i := (Finset.mem_filter.mp (T.max'_mem hT)).2
      have hsize : T.card ≤ b.val-i.val := by
        have hc := Finset.card_le_card_of_injOn (s := T) (t := Finset.range (b.val-i.val))
          (fun j : Fin r ↦ j.val-(i.val+1)) (fun j hj ↦ by
            have h1 : i.val < j.val := (Finset.mem_filter.mp hj).2.1
            have h2 : j.val ≤ b.val := T.le_max' j hj
            apply Finset.mem_range.mpr
            change j.val-(i.val+1) < b.val-i.val
            omega)
          (fun j hj j' hj' h ↦ by
            have h1 : i.val < j.val := (Finset.mem_filter.mp hj).2.1
            have h2 : i.val < j'.val := (Finset.mem_filter.mp hj').2.1
            change j.val-(i.val+1) = j'.val-(i.val+1) at h
            exact Fin.ext (by omega))
        simpa only [Finset.card_range] using hc
      have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans hL) (b.val-i.val))
        (hbj.2.le.trans (le_max_right 1 (u i)))
      rw [Real.log_pow] at hlog
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize : (T.card:ℝ) ≤ (b.val-i.val:ℕ)) hl.le).trans hlog
    · have hzero : chargedDates L u i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      simpa [hzero] using (Real.log_nonneg (le_max_left 1 (u i)))
  have hu : (exceptionalDates L u).card ≤ ∑ i, (chargedDates L u i).card :=
    Finset.card_biUnion_le
  have hu' : ((exceptionalDates L u).card:ℝ) ≤ ∑ i, ((chargedDates L u i).card:ℝ) := by exact_mod_cast hu
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hu' hl.le
    _ = _ := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ hf i)

/-- Sum of the decaying earlier-row weights (indeed <=1/(L-1)). -/
theorem date_geometric_sum {L : ℝ} (hL : 2 ≤ L) (j : ℕ) :
    (∑ i ∈ Finset.range j, 1/L^(j-i)) ≤ 2/L := by
  have hL0 : 0 < L := by linarith
  have h1 : 2/L ≤ 1 := (div_le_one hL0).mpr hL
  induction j with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have he (i : ℕ) (hi : i ∈ Finset.range j) : 1/L^(j+1-i) = (1/L^(j-i))/L := by
      rw [show j+1-i=j-i+1 by have := Finset.mem_range.mp hi; omega,pow_succ]
      ring
    rw [Finset.sum_congr rfl he, ← Finset.sum_div, show j+1-j=1 by omega, pow_one, ← add_div]
    apply (div_le_div_iff_of_pos_right hL0).mpr
    linarith only [ih,h1]

end LastIterate.Signs
