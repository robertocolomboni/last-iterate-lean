module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence. -/
public section
namespace LastIterate.Moments
open scoped BigOperators
noncomputable section

@[expose] def harmonic (n : ℕ) : ℝ := ∑ k ∈ Finset.Ico 1 (n+1),1/(k:ℝ)
@[expose] def suffixMean (e : ℕ → ℝ) (n k : ℕ) :=
  (∑ t ∈ Finset.Ico (n+1-k) (n+1),e t)/k

theorem suffixMean_step (e : ℕ → ℝ) {n k : ℕ} (hk : 0<k) (hkn : k≤n) {a : ℝ}
    (hpair : (∑ t ∈ Finset.Ico (n-k) (n+1),(e t-e (n-k)))≤((k:ℝ)+1)*a) :
    suffixMean e n k - suffixMean e n (k+1)≤a/k := by
  have hs : n-k<n+1 := by omega
  have hcard : n+1-(n-k)=k+1 := by omega
  have hid := Finset.sum_eq_sum_Ico_succ_bot hs e
  rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ico,hcard,nsmul_eq_mul,Nat.cast_add_one,hid] at hpair
  rw [suffixMean,suffixMean,show n+1-(k+1)=n-k by omega,show n+1-k=n-k+1 by omega,hid,Nat.cast_add_one]
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  field_simp
  linarith only [hpair]

theorem suffix_harmonic (e : ℕ → ℝ) (n : ℕ) {a b : ℝ}
    (hfull : suffixMean e n (n+1)≤b+a)
    (hpairs : ∀ k, 0<k → k≤n →
      (∑ t ∈ Finset.Ico (n-k) (n+1),(e t-e (n-k)))≤((k:ℝ)+1)*a) :
    e n≤b+a*(1+harmonic n) := by
  have h := Finset.sum_le_sum (s := Finset.Ico 1 (n+1)) (f := fun k ↦ suffixMean e n k-suffixMean e n (k+1))
    (g := fun k ↦ a/k) (fun k hk ↦ suffixMean_step e (Finset.mem_Ico.mp hk).1 (Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2)
      (hpairs k (Finset.mem_Ico.mp hk).1 (Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2)))
  have htel : (∑ k ∈ Finset.Ico 1 (n+1),(suffixMean e n k-suffixMean e n (k+1))) =
      suffixMean e n 1-suffixMean e n (n+1) := by
    simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun t ↦ -suffixMean e n t) (show 1≤n+1 by omega)
  have hfirst : suffixMean e n 1=e n := by simp [suffixMean]
  have hr : (∑ k ∈ Finset.Ico 1 (n+1),a/(k:ℝ))=a*harmonic n := by
    simp [harmonic,Finset.mul_sum,div_eq_mul_inv]
  rw [htel,hfirst,hr] at h
  linarith only [h,hfull]

end
end LastIterate.Moments
