module

public import LastIterate.Rotation.Integration
public import LastIterate.ProxExistence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual smooth proximal updates give the forward/return identity -/
public section
namespace LastIterate.Rotation
open Set Finset
open scoped BigOperators

/-- Stationarity at the unconstrained proximal minimizer gives the
inverse relation, with the sign and stepsize from the manuscript. -/
theorem inverse_of_exact {f : ℝ → ℝ} {η x p d : ℝ} (hη : 0 < η)
    (hp : IsExactProx univ f η x p) (hd : HasDerivAt f d p) : p + η*d=x := by
  have hm := hp.2.isLocalMin (Filter.univ_mem)
  have hder : HasDerivAt (fun z ↦ f z + ‖z-x‖^2/(2*η)) (d + (p-x)/η) p := by
    simp only [Real.norm_eq_abs, sq_abs]
    convert! hd.add ((((hasDerivAt_id p).sub_const x).pow 2).div_const (2*η)) using 1
    simp only [id_eq, Nat.cast_ofNat]
    field_simp
    ring
  have h := hm.hasDerivAt_eq_zero hder
  field_simp at h
  linarith

variable {n : ℕ} [NeZero n]

/-- Smooth case of the cyclic lemma. All Pᵢ are actual unconstrained
proximal maps; common strong monotonicity is imposed only on the derivatives
of this temporary smooth family, never on the original sample losses. -/
theorem smooth_cyclic {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {f d P : Fin n → ℝ → ℝ} (hc : ∀ i, Continuous (d i))
    (hd : ∀ i s, HasDerivAt (f i) (d i s) s)
    (hm : ∀ i ⦃x y⦄, x ≤ y → κ*(y-x) ≤ d i y - d i x)
    (hp : ∀ i x, IsExactProx univ (f i) η x (P i x)) (w u : ℝ) :
    (∑ i, (f i (backward P i n w)-f i u)) / n ≤ (w-u)^2/(2*n*η) := by
  let B i (s : ℝ) := s+η*d i s
  have hB i : Continuous (B i) := continuous_id.add (continuous_const.mul (hc i))
  have hexp i : Expands (η*κ) (B i) := by
    intro x y h
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_left (hm i h) hη.le]
  have hs i s : HasDerivAt (fun v ↦ η*f i v) (B i s-s) s := by
    simpa [B] using (hd i s).const_mul η
  have hi i x : B i (P i x) = x := inverse_of_exact hη (hp i x) (hd i _)
  have hy i : round B i (backward P i n w)=w := forward_backward B P hi i n w
  have h := integrate_rotation (mul_pos hη hκ) hB hexp hs hy u
  simp only [← mul_sub, ← mul_sum] at h
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_div_iff₀ hn (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h hn.le]

end LastIterate.Rotation
