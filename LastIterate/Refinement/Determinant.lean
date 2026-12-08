module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Matrix Finset
open scoped BigOperators Matrix
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
noncomputable abbrev square (v : Vec d) := v ⬝ᵥ v
noncomputable abbrev quadratic (A : Mat d) (v : Vec d) := v ⬝ᵥ (A *ᵥ v)
noncomputable abbrev leverage (A : Mat d) (v : Vec d) := quadratic A⁻¹ v
noncomputable abbrev outer (v : Vec d) := vecMulVec v v
noncomputable def gram (b₀ : ℝ) (v : ℕ → Vec d) (t : ℕ) : Mat d :=
  b₀ • 1 + ∑ i ∈ range t,outer (v i)

@[simp] theorem gram_zero (b : ℝ) (v : ℕ → Vec d) : gram b v 0 = b • 1 := by simp [gram]

theorem outer_psd (v : Vec d) : (outer v).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star v
theorem gram_succ (b₀ : ℝ) (v : ℕ → Vec d) (i : ℕ) : gram b₀ v (i+1)=gram b₀ v i+outer (v i) := by
  simp [gram,sum_range_succ,add_assoc]
theorem gram_pos {b₀ : ℝ} (hb₀ : 0<b₀) (v : ℕ → Vec d) (i : ℕ) : (gram b₀ v i).PosDef := by
  induction i with
  | zero => simpa [gram] using (PosDef.one (n:=Fin d) (R:=ℝ)).smul hb₀
  | succ i ih => rw [gram_succ]; exact ih.add_posSemidef (outer_psd _)
theorem quadratic_nonneg {A : Mat d} (h : A.PosSemidef) (v : Vec d) : 0≤quadratic A v := by
  simpa using h.dotProduct_mulVec_nonneg v
theorem square_nonneg (v : Vec d) : 0≤square v := by
  simpa [quadratic] using quadratic_nonneg (PosSemidef.one (n:=Fin d) (R:=ℝ)) v
theorem outer_quadratic (x y : Vec d) : quadratic (outer x) y = (x ⬝ᵥ y)^2 := by
  simp only [quadratic,outer,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm y x,sq]; rfl
theorem gram_quadratic (b₀ : ℝ) (v : ℕ → Vec d) (t : ℕ) (y : Vec d) :
    quadratic (gram b₀ v t) y = b₀*square y+∑ j ∈ range t,(v j ⬝ᵥ y)^2 := by
  induction t with
  | zero => simp [gram,quadratic,square,smul_mulVec,dotProduct_smul]
  | succ t ih =>
    rw [gram_succ,show quadratic (_+_) y = quadratic (gram b₀ v t) y+quadratic (outer (v t)) y by
      simp [quadratic,add_mulVec,dotProduct_add],ih,outer_quadratic,sum_range_succ,add_assoc]

theorem inverse_apply {A : Mat d} (h : A.PosDef) (x : Vec d) : A *ᵥ (A⁻¹ *ᵥ x)=x := by
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),one_mulVec]
theorem dot_sym {A : Mat d} (h : A.PosDef) (u y : Vec d) :
    u ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ u) := by simpa using h.isHermitian.star_dotProduct_mulVec_comm u y
theorem weighted_cauchy {A : Mat d} (h : A.PosDef) (x y : Vec d) :
    (x ⬝ᵥ y)^2 ≤ leverage A x * quadratic A y := by
  let u := A⁻¹ *ᵥ x
  have hc := h.star_dotProduct_mulVec_mul_le u y
  have hxy : u ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by rw [dot_sym h,inverse_apply h,dotProduct_comm]
  have huu : u ⬝ᵥ (A *ᵥ u) = leverage A x := by rw [inverse_apply h,dotProduct_comm]
  simpa only [star_trivial,hxy,huu,← sq] using hc
theorem gram_leverage_le_one {b₀ : ℝ} (hb₀ : 0<b₀) (v : ℕ → Vec d) (i : ℕ) (hv : square (v i)≤b₀) :
    leverage (gram b₀ v i) (v i)≤1 := by
  let A := gram b₀ v i
  let x := v i
  let u := A⁻¹ *ᵥ x
  have hA : A.PosDef := gram_pos hb₀ v i
  have hh : quadratic A u = leverage A x := by change u ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ x)) = _; rw [inverse_apply hA,dotProduct_comm]
  have he := gram_quadratic b₀ v i u
  change quadratic A u = _ at he
  rw [hh] at he
  have hc := weighted_cauchy (PosDef.one (n:=Fin d) (R:=ℝ)) x u
  have hc' : (leverage A x)^2≤square x*square u := by simpa [leverage,quadratic,square,u] using hc
  have h1 := mul_le_mul_of_nonneg_right hv (square_nonneg u)
  change square x*square u≤_ at h1
  have hs : 0≤∑ j ∈ range i, (v j ⬝ᵥ u)^2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  change leverage A x≤1
  by_contra! hl; nlinarith only [hc',he,h1,hs,mul_pos (sub_pos.mpr hl) (lt_trans zero_lt_one hl)]
theorem det_rank_one {A : Mat d} (h : A.PosDef) (v : Vec d) :
    (A+outer v).det=A.det*(1+leverage A v) := by
  rw [outer,vecMulVec_eq Unit,det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    det_unique (n:=Unit),Matrix.add_apply,Matrix.one_apply_eq,Matrix.mul_assoc,← replicateCol_mulVec,
    replicateRow_mul_replicateCol_apply]

theorem min_one_le_twice_log {a : ℝ} (ha : 0≤a) : min 1 a ≤ 2*Real.log (1+a) := by
  have hp : 0<1+a := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hp
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne',one_mul] at hh
  have hl := Real.log_nonneg (by linarith : 1≤1+a)
  rcases le_total a 1 with h₁|h₁
  · rw [min_eq_right h₁]; nlinarith only [hh,mul_le_mul_of_nonneg_left h₁ hl]
  · rw [min_eq_left h₁]
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    have hm := Real.log_le_log (show (0:ℝ)<2 by norm_num) (by linarith : 2≤1+a)
    norm_num at h2; linarith

/-- Elliptical potential for arbitrary positive-definite starting matrix and
arbitrary rank-one additions, with no a priori bound on leverage. -/
theorem determinant_budget (A : ℕ → Mat d) (v : ℕ → Vec d) (h₀ : (A 0).PosDef)
    (hs : ∀ i,A (i+1)=A i+outer (v i)) (N : ℕ) :
    (∑ i ∈ range N,min 1 (leverage (A i) (v i))) ≤
      2*(Real.log (A N).det-Real.log (A 0).det) := by
  have hA (i : ℕ) : (A i).PosDef := by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [hs]; exact ih.add_posSemidef (outer_psd _)
  induction N with
  | zero => simp
  | succ i ih =>
    have hq : 0≤leverage (A i) (v i) := quadratic_nonneg (hA i).inv.posSemidef _
    rw [sum_range_succ,hs i,det_rank_one (hA i),Real.log_mul (hA i).det_pos.ne' (by positivity)]
    linarith only [ih,min_one_le_twice_log hq]
end LastIterate.Refinement
