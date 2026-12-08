module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Numerical coefficients in the external prescribed path, Beretta–Cesari–
Colomboni–Paudice, arXiv:2607.15980v3 §5.1 and Appendix B.1. Phases are
indexed from zero; the reverse index is k-1-i. -/
public section
namespace LastIterate.Dimension
open Set Real
open scoped BigOperators
noncomputable section

@[expose] def decay (j : ℕ) : ℝ := (1/10:ℝ)^j
@[expose] def rootEps {k : ℕ} (i : Fin k) := decay i.rev.val / sqrt 12
@[expose] def eps {k : ℕ} (i : Fin k) := (rootEps i)^2
@[expose] def repeats {k : ℕ} (i : Fin k) := 3*100^i.rev.val

theorem decay_pos (j : ℕ) : 0<decay j := pow_pos (by norm_num) _
theorem decay_le_one (j : ℕ) : decay j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem decay_anti {i j : ℕ} (h : i≤j) : decay j≤decay i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem rootEps_pos {k : ℕ} (i : Fin k) : 0<rootEps i := div_pos (decay_pos _) (by positivity)
theorem rootEps_le {k : ℕ} (i : Fin k) : rootEps i≤decay i.rev.val/3 := by
  have : 3≤sqrt (12:ℝ) := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤12),sqrt_nonneg (12:ℝ)]
  exact div_le_div_of_nonneg_left (decay_pos _).le (by norm_num) this

theorem repeats_eps {k : ℕ} (i : Fin k) : (repeats i:ℝ)*eps i=1/4 := by
  rw [repeats,eps,rootEps,decay,div_pow,sq_sqrt (by norm_num : (0:ℝ)≤12)]
  push_cast
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  norm_num
  field_simp
  rw [mul_assoc 3,← mul_pow]
  norm_num

theorem eps_le {k : ℕ} (i : Fin k) : eps i≤1/12 := by
  rw [eps,rootEps,div_pow,sq_sqrt (by norm_num : (0:ℝ)≤12)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (decay_pos _).le (decay_le_one _)) (by norm_num)

/-- A finite injective selection of nonnegative exponents has total mass
at most the infinite geometric series. We use only a finite geometric sum. -/
theorem decay_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : Set.InjOn f s) : ∑ i ∈ s,decay (f i)≤10/9 := by
  let N := (s.image f).sup id+1
  have hs : s.image f ⊆ Finset.range N := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  rw [← Finset.sum_image hf]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ ↦ (decay_pos j).le)).trans ?_
  have h : ∀ n : ℕ, (∑ j ∈ Finset.range n,decay j)+10/9*decay n=10/9 := by
    intro n
    induction n with
    | zero => norm_num [decay]
    | succ n ih => rw [Finset.sum_range_succ,show decay (n+1)=decay n*(1/10) from pow_succ ..]; linarith
  linarith only [h N, mul_nonneg (by norm_num : (0:ℝ)≤10/9) (decay_pos N).le]

theorem decay_sum_pos {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : Set.InjOn f s) (hp : ∀ i∈s, 0<f i) : ∑ i ∈ s,decay (f i)≤1/9 := by
  have hi : Set.InjOn (fun i ↦ f i-1) s := by
    intro a ha b hb hab
    change f a-1=f b-1 at hab
    exact hf ha hb (by have := hp a ha; have := hp b hb; omega)
  have h := decay_sum s _ hi
  have he : (∑ i ∈ s,decay (f i))=(∑ i ∈ s,decay (f i-1))*(1/10) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi'
    conv_lhs => rw [show f i=f i-1+1 by have := hp i hi'; omega]
    exact pow_succ .. 
  rw [he]
  linarith

end
end LastIterate.Dimension
