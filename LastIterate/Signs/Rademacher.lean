module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The independent signs in `sign:growth`

Uniform averaging is over the actual finite sign cube. An elementary
second/fourth-moment calculation proves the L¹ Khintchine lower bound with
constant 1/2. The manuscript needs only a numerical constant; the optional
sharp value cited there is not claimed here.
-/

public section

namespace LastIterate.Signs

open scoped BigOperators

@[expose] def sign (b : Bool) : ℝ := if b then 1 else -1

@[expose] noncomputable def signedSum {n : ℕ} (x : Fin n → ℝ) (σ : Fin n → Bool) : ℝ :=
  ∑ i, sign (σ i) * x i

/-- Splitting the first uniform sign leaves a uniform independent tail. -/
theorem sign_mean_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    (𝔼 σ, f (signedSum x σ)) =
      𝔼 τ, (f (signedSum (fun i ↦ x i.succ) τ + x 0) +
        f (signedSum (fun i ↦ x i.succ) τ - x 0)) / 2 := by
  let e : (Fin (n+1) → Bool) ≃ (Fin n → Bool) × Bool :=
    (Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)).symm.trans (Equiv.prodComm _ _)
  let g (u : (Fin n → Bool) × Bool) := f (signedSum (fun i ↦ x i.succ) u.1 + sign u.2 * x 0)
  have he : (𝔼 σ, f (signedSum x σ)) = 𝔼 u, g u := by
    apply Fintype.expect_equiv e
    intro σ
    simp only [signedSum, Fin.sum_univ_succ, g, e, Equiv.trans_apply, Equiv.prodComm_apply]
    congr 1
    exact add_comm _ _
  rw [he, ← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro τ _
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  simp [g, sign, sub_eq_add_neg]

theorem sign_second_moment {n : ℕ} (x : Fin n → ℝ) :
    (𝔼 σ, signedSum x σ ^ 2) = ∑ i, x i ^ 2 := by
  induction n with
  | zero => simp [signedSum]
  | succ n ih =>
    rw [sign_mean_succ x (fun z ↦ z^2)]
    have hpoly (s a : ℝ) : ((s+a)^2 + (s-a)^2)/2 = s^2 + a^2 := by ring
    simp only [hpoly, Finset.expect_add_distrib, Fintype.expect_const, ih, Fin.sum_univ_succ]
    exact add_comm _ _

theorem sign_fourth_moment_le {n : ℕ} (x : Fin n → ℝ) :
    (𝔼 σ, signedSum x σ ^ 4) ≤ 3 * (∑ i, x i ^ 2)^2 := by
  induction n with
  | zero => simp [signedSum]
  | succ n ih =>
    rw [sign_mean_succ x (fun z ↦ z^4)]
    have hpoly (s a : ℝ) : ((s+a)^4 + (s-a)^4)/2 = s^4 + (6*a^2)*s^2 + a^4 := by ring
    simp only [hpoly, Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const,
      sign_second_moment, Fin.sum_univ_succ]
    nlinarith only [ih (fun i ↦ x i.succ), sq_nonneg ((x 0)^2)]

/-- The L¹ Khintchine inequality required by the random-sign step in
`sign:growth`. This is a theorem of the uniform cube, not an assumption about
the distribution of a block or its symmetrized copy. -/
theorem l1_khintchine {n : ℕ} (x : Fin n → ℝ) :
    Real.sqrt (∑ i, x i ^ 2) ≤ 2 * (𝔼 σ, |signedSum x σ|) := by
  let c := Real.sqrt (∑ i, x i ^ 2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c^2 = ∑ i, x i^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have ht (t : ℝ) : 12*c^2*t^2 ≤ t^4 + (16*c^3)*|t| := by
    have hprod := mul_nonneg (mul_nonneg (abs_nonneg t) (sq_nonneg (|t|-2*c)))
      (show 0 ≤ |t|+4*c by linarith only [abs_nonneg t, hc])
    have hp : 12*c^2*|t|^2 ≤ |t|^4 + (16*c^3)*|t| := by linarith only [hprod]
    simpa only [show |t|^4 = (|t|^2)^2 by ring, sq_abs, ← pow_mul] using hp
  have hpt := Finset.expect_le_expect (s := Finset.univ)
    (fun (σ : Fin n → Bool) _ ↦ ht (signedSum x σ))
  simp only [← Finset.mul_expect, Finset.expect_add_distrib, sign_second_moment, ← hc2] at hpt
  have h4 := sign_fourth_moment_le x
  rw [← hc2] at h4
  have habs : 0 ≤ (𝔼 σ, |signedSum x σ|) := Finset.expect_nonneg (fun _ _ ↦ abs_nonneg _)
  change c ≤ _
  rcases eq_or_lt_of_le hc with he | hpos
  · rw [← he]
    exact mul_nonneg (by norm_num) habs
  · by_contra! hbad
    have hsmall := mul_lt_mul_of_pos_left hbad (pow_pos hpos 3)
    nlinarith only [hsmall, hpt, h4, pow_pos hpos 4]

end LastIterate.Signs
