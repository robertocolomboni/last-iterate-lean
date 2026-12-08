module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The discrete backward schedule in `orbit:diss`, with the exact exponent
log 2/log 36. No concentration or optimization assumptions occur here. -/

public section
namespace LastIterate
open Real

@[expose] def lookLag (m j : ℕ) := 36^j*m
@[expose] def lookSpan (m : ℕ) : ℕ → ℕ
  | 0 => m
  | j+1 => lookSpan m j + lookLag m (j+1)
@[expose] noncomputable def lookBeta : ℝ := log 2 / log 36

theorem lookLag_succ (m j : ℕ) : lookLag m (j+1) = 36*lookLag m j := by
  simp [lookLag,pow_succ]; ring

theorem lookSpan_bounds (m j : ℕ) : lookLag m j ≤ lookSpan m j ∧ lookSpan m j ≤ 2*lookLag m j := by
  induction j with
  | zero => simp [lookSpan, lookLag]; omega
  | succ j ih =>
    rw [lookSpan,lookLag_succ]
    omega

/-- The last backward residual problem uses lag k≤N≤38k, with no rounding
ambiguity when the recursion takes zero steps. -/
theorem exists_lookback_terminal {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    ∃ l : ℕ, lookSpan m l ≤ N ∧ N < lookSpan m (l+1) ∧
      lookLag m l ≤ N ∧ N ≤ 38*lookLag m l := by
  have hx (j) : 0 < lookLag m j := Nat.mul_pos (by positivity) hm
  have hstep (j) : lookSpan m j < lookSpan m (j+1) := by
    rw [lookSpan]
    exact Nat.lt_add_of_pos_right (hx _)
  have hmain : ∃ l, lookSpan m l ≤ N ∧ N < lookSpan m (l+1) := by
    induction N, hmN using Nat.le_induction with
    | base => exact ⟨0, le_rfl, hstep 0⟩
    | succ k _ ih =>
      obtain ⟨j,h₁,h₂⟩ := ih
      by_cases hh : k+1 < lookSpan m (j+1)
      · exact ⟨j,by omega,hh⟩
      · exact ⟨j+1,by omega,by have := hstep (j+1); omega⟩
  obtain ⟨l,h₁,h₂⟩ := hmain
  have hl := lookSpan_bounds m l
  refine ⟨l,h₁,h₂,hl.1.trans h₁,?_⟩
  rw [lookSpan,lookLag_succ] at h₂
  omega

theorem lookSpan_mono (m : ℕ) : Monotone (lookSpan m) :=
  monotone_nat_of_le_succ fun j ↦ by rw [lookSpan]; omega

theorem lookBeta_pos : 0 < lookBeta := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))

theorem lookBeta_le_one : lookBeta ≤ 1 := by
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<36))).mpr
  simpa using Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤36)

theorem thirtysix_rpow_lookBeta : (36:ℝ)^lookBeta = 2 := by
  rw [rpow_def_of_pos (by norm_num)]
  dsimp [lookBeta]
  rw [mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<36)).ne', exp_log (by norm_num)]

theorem lookback_discount {m N l : ℕ} (hm : 0 < m) (hN : 0 < N)
    (hstop : N ≤ 38*lookLag m l) : (1/2:ℝ)^l ≤ 38^lookBeta*((m:ℝ)/N)^lookBeta := by
  have hk : 0 < (lookLag m l:ℝ) := by simp [lookLag]; positivity
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hratio : (m:ℝ)/lookLag m l ≤ 38*((m:ℝ)/N) := by
    field_simp
    have hsg : (N:ℝ) ≤ 38*(lookLag m l:ℝ) := by exact_mod_cast hstop
    nlinarith [mul_le_mul_of_nonneg_left hsg (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have he : ((m:ℝ)/lookLag m l)^lookBeta = (1/2:ℝ)^l := by
    have hratio' : (m:ℝ)/lookLag m l = ((36:ℝ)^l)⁻¹ := by
      simp only [lookLag, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [hratio', inv_rpow (by positivity), ← rpow_natCast, ← rpow_mul (by norm_num),
      mul_comm (l:ℝ) lookBeta, rpow_mul (by norm_num), thirtysix_rpow_lookBeta, rpow_natCast]
    simp [one_div]
  rw [← he, ← mul_rpow (by norm_num) (by positivity)]
  exact rpow_le_rpow (by positivity) hratio lookBeta_pos.le

/-- Unwind a chain in which each lookback halves the subsequent normalized
residual. The initial residual retains its full discount without a union bound. -/
theorem lookback_unwind (R e : ℕ → ℝ) (l : ℕ)
    (h : ∀ j < l, R j ≤ e j + (1/2)*R (j+1)) :
    R 0 ≤ ∑ j ∈ Finset.range l, (1/2:ℝ)^j*e j + (1/2:ℝ)^l*R l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hh := ih (fun j hj ↦ h j (by omega))
    have hl := mul_le_mul_of_nonneg_left (h l (by omega)) (by positivity : 0 ≤ (1/2:ℝ)^l)
    rw [Finset.sum_range_succ, pow_succ]
    linarith only [hh,hl]

end LastIterate
