module

public import LastIterate.Signs.DateBlocks
import Mathlib.Tactic.Positivity

/-! # Geometric dates and the scale comparison for the latest block -/
public section
namespace LastIterate.Signs

open MeasureTheory
open scoped BigOperators

/-- One-based dates with the zero date inserted. The source base Q is
chosen as L^4, so the source's quarter powers are ordinary natural powers. -/
structure SignDates (L r : ℕ) where
  t : ℝ
  one_le_t : 1 ≤ t
  date : ℕ → ℕ
  date_zero : date 0 = 0
  lower : ∀ i < r, t*(L:ℝ)^(4*i) ≤ date (i+1)
  upper : ∀ i < r, (date (i+1):ℝ) < 2*t*(L:ℝ)^(4*i)

namespace SignDates
variable {L r : ℕ} (d : SignDates L r)

@[expose] def len (i : ℕ) := d.date (i+1) - d.date i

theorem date_pos (hL : 1 ≤ L) {i : ℕ} (hi : i < r) : 0 < d.date (i+1) := by
  have h := d.lower i hi
  have ht := zero_lt_one.trans_le d.one_le_t
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  exact_mod_cast lt_of_lt_of_le (mul_pos ht (pow_pos hl _)) h

theorem spacing {i j : ℕ} (hij : i ≤ j) (hj : j < r) :
    (d.date (i+1):ℝ)*(L:ℝ)^(4*(j-i)) ≤ 2*d.date (j+1) := by
  calc
    _ ≤ (2*d.t*(L:ℝ)^(4*i))*(L:ℝ)^(4*(j-i)) :=
      mul_le_mul_of_nonneg_right (d.upper i (hij.trans_lt hj)).le (by positivity)
    _ = 2*(d.t*(L:ℝ)^(4*j)) := by
      rw [mul_assoc (2*d.t), ← pow_add, show 4*i+4*(j-i)=4*j by omega]
      ring
    _ ≤ _ := by gcongr; exact d.lower j hj

theorem double_le_next (hL : 2 ≤ L) {i : ℕ} (hi : i < r) : 2*d.date i ≤ d.date (i+1) := by
  cases i with
  | zero => simp [d.date_zero]
  | succ i =>
    have hs := d.spacing (Nat.le_succ i) hi
    simp only [show i+1-i=1 by omega, Nat.mul_one] at hs
    have hh : (4:ℝ) ≤ (L:ℝ)^4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by exact_mod_cast hL : (2:ℝ) ≤ L) 4
      norm_num at h
      linarith
    have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (d.date (i+1)))
    exact_mod_cast (show 2*(d.date (i+1):ℝ) ≤ d.date (i+1+1) by linarith only [hs,h])

theorem date_mono (hL : 2 ≤ L) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : d.date i ≤ d.date j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans ((by omega : d.date j ≤ 2*d.date j).trans (d.double_le_next hL (by omega)))

theorem len_pos (hL : 2 ≤ L) {i : ℕ} (hi : i < r) : 0 < d.len i := by
  have h1 := d.double_le_next hL hi
  have h2 := d.date_pos (by omega : 1 ≤ L) hi
  dsimp [len]
  omega

theorem len_mono (hL : 2 ≤ L) {i j : ℕ} (hij : i ≤ j) (hj : j < r) : d.len i ≤ d.len j := by
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  · have h1 := d.date_mono hL (Nat.succ_le_of_lt hij) hj.le
    have h2 := d.double_le_next hL hj
    change d.date (i+1) ≤ d.date j at h1
    dsimp [len]
    omega

theorem date_add_len (hL : 2 ≤ L) {i : ℕ} (hi : i < r) : d.date i + d.len i = d.date (i+1) :=
  Nat.add_sub_of_le (d.date_mono hL (Nat.le_succ _) hi)

variable {q : ℕ} {μ : Measure (RowVector q)} [IsProbabilityMeasure μ]

/-- For two dates, a_i <= 16 L^(-2(j-i)) a_j, expressed without division.
The numerical 16 bounds the manuscript's K sqrt(2) at K=8. -/
theorem moment_spacing (hL : 2 ≤ L) (hiμ : Integrable id μ) (hc : (∫ x, x ∂μ)=0) (v : RowVector q)
    {i j : ℕ} (hij : i ≤ j) (hj : j < r) :
    projectedMoment μ v (d.date (i+1)) * (L:ℝ)^(2*(j-i)) ≤ 16*projectedMoment μ v (d.date (j+1)) := by
  let x := (d.date (i+1):ℝ)/(d.date (j+1):ℝ)
  let z := (L:ℝ)^(2*(j-i))
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have ha := projectedMoment_nonneg (μ := μ) v (d.date (j+1))
  have hd : (0:ℝ) < d.date (j+1) := by exact_mod_cast d.date_pos (by omega : 1 ≤ L) hj
  have hsq : z^2 = (L:ℝ)^(4*(j-i)) := by dsimp [z]; rw [← pow_mul]; congr 1; omega
  have hratio : x*z^2 ≤ 2 := by
    dsimp only [x]
    rw [hsq, div_mul_eq_mul_div, div_le_iff₀ hd]
    exact d.spacing hij hj
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hr : Real.sqrt x * z ≤ 2 := by
    have hh : (Real.sqrt x * z)^2 ≤ 2 := by rwa [mul_pow, Real.sq_sqrt hx]
    nlinarith only [hh]
  have hg := projectedMoment_growth hiμ hc v (d.date_pos (by omega) (hij.trans_lt hj))
    (d.date_mono hL (Nat.succ_le_succ hij) hj)
  have hmul := mul_le_mul_of_nonneg_right hg hz
  have hscale := mul_le_mul_of_nonneg_right hr ha
  change _ * z ≤ _
  change _ ≤ 8*Real.sqrt x*_ *z at hmul
  linarith only [hmul,hscale]

/-- Latest block carries at least half of the scale of the entire prefix,
and is bounded above by it. No moment comparison between rows is assumed. -/
theorem moment_len_comparable (hL : 8 ≤ L) (hiμ : Integrable id μ) (hc : (∫ x, x ∂μ)=0)
    (v : RowVector q) {j : ℕ} (hj : j < r) :
    projectedMoment μ v (d.date (j+1))/2 ≤ projectedMoment μ v (d.len j) ∧
      projectedMoment μ v (d.len j) ≤ projectedMoment μ v (d.date (j+1)) := by
  refine ⟨?_, projectedMoment_mono hiμ hc v (Nat.sub_le ..)⟩
  have hadd := projectedMoment_subadd hiμ v (d.date j) (d.len j)
  rw [d.date_add_len (by omega) hj] at hadd
  cases j with
  | zero => simp only [d.date_zero, projectedMoment_zero, zero_add] at hadd; linarith only [hadd,
      projectedMoment_nonneg (μ := μ) v (d.date 1)]
  | succ i =>
    have h := d.moment_spacing (by omega) hiμ hc v (Nat.le_succ i) hj
    simp only [show i+1-i=1 by omega, Nat.mul_one] at h
    have hpow : (32:ℝ) ≤ (L:ℝ)^2 := by
      have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) (by exact_mod_cast hL : (8:ℝ) ≤ L) 2
      norm_num at h'
      linarith
    have h' := mul_le_mul_of_nonneg_left hpow (projectedMoment_nonneg (μ := μ) v (d.date (i+1)))
    linarith only [h,h',hadd]

end SignDates
end LastIterate.Signs
