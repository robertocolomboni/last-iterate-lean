module
public import LastIterate.Refinement.Determinant
import Mathlib.Tactic.FieldSimp

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Matrix Finset
open scoped BigOperators Matrix
variable {d : ℕ}

theorem trace_gram (b : ℝ) (v : ℕ → Vec d) (N : ℕ) :
    (gram b v N).trace = d*b+∑ i ∈ range N,square (v i) := by
  induction N with
  | zero => simp [mul_comm]
  | succ i ih =>
    rw [gram_succ,trace_add,ih,outer,trace_vecMulVec,sum_range_succ,add_assoc]

/-- The tangent-line inequality for log is summed over the actual positive
eigenvalues, not an externally supplied spectrum or an assumed AM--GM bound. -/
theorem spectral_log_det {A : Mat d} (hA : A.PosDef) {scale : ℝ} (hs : 0<scale) :
    Real.log A.det ≤ d*Real.log scale + A.trace/scale - d := by
  let e := hA.isHermitian.eigenvalues
  have he (i : Fin d) : 0<e i := hA.eigenvalues_pos i
  have hdet : A.det=∏ i,e i := hA.isHermitian.det_eq_prod_eigenvalues
  have htr : A.trace=∑ i,e i := hA.isHermitian.trace_eq_sum_eigenvalues
  have ht (i : Fin d) : Real.log (e i) ≤ Real.log scale + e i / scale - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (he i) hs)
    rw [Real.log_div (he i).ne' hs.ne'] at h
    linarith
  rw [hdet,Real.log_prod (fun i _ ↦ (he i).ne'),htr]
  calc
    _ ≤ ∑ i : Fin d, (Real.log scale+e i / scale-1) := sum_le_sum (fun i _ ↦ ht i)
    _ = _ := by simp [sum_sub_distrib,sum_add_distrib,sum_div]

theorem log_det_gram_cap {b : ℝ} (hb : 0<b) (hd : 0<d) (v : ℕ → Vec d) (N : ℕ)
    (hv : ∀ i<N,square (v i) ≤ b) :
    Real.log (gram b v N).det ≤ d * Real.log (b * (1+N/d)) := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  let scale := b * (1+(N:ℝ)/d)
  have hs : 0<scale := by dsimp [scale]; positivity
  have hsum : (∑ i ∈ range N,square (v i)) ≤ N*b := by
    simpa using sum_le_sum (s:=range N) (fun i hi ↦ hv i (mem_range.mp hi))
  have hf : (d:ℝ)*scale = d*b+N*b := by dsimp [scale]; field_simp
  have htr : (gram b v N).trace/scale ≤ d := by
    rw [div_le_iff₀ hs,hf,trace_gram]; linarith only [hsum]
  exact (spectral_log_det (gram_pos hb v N) hs).trans (by linarith only [htr])

/-- The exact truncated Gram budget used for the grid, for arbitrary prefix
length (including zero), with the actual factor 2d and the dimension inside
the logarithm. -/
theorem elliptical_potential {b : ℝ} (hb : 0<b) (hd : 0<d) (v : ℕ → Vec d) (N : ℕ)
    (hv : ∀ i<N,square (v i) ≤ b) :
    (∑ i ∈ range N,leverage (gram b v i) (v i)) ≤ 2*d*Real.log (1+N/d) := by
  have h := determinant_budget (gram b v) v (gram_pos hb v 0) (gram_succ b v) N
  have heq : (∑ i ∈ range N,min 1 (leverage (gram b v i) (v i))) =
      ∑ i ∈ range N,leverage (gram b v i) (v i) := by
    exact sum_congr rfl (fun i hi ↦ min_eq_right (gram_leverage_le_one hb v i (hv i (mem_range.mp hi))))
  rw [heq] at h
  have h0 : Real.log (gram b v 0).det = d*Real.log b := by simp [Real.log_pow]
  have ht := log_det_gram_cap hb hd v N hv
  have hp : 0 < 1+(N:ℝ)/d := by positivity
  rw [Real.log_mul hb.ne' hp.ne'] at ht
  rw [h0] at h
  linarith only [h,ht]
end LastIterate.Refinement
