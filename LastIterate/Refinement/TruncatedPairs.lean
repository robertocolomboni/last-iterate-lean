module
public import LastIterate.Refinement.SpectralBudget
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Matrix Finset
open scoped RealInnerProductSpace BigOperators Matrix
variable {d : ℕ}
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem coord_dot (x y : Euc d) : (fun j ↦ x j) ⬝ᵥ (fun j ↦ y j) = ⟪x,y⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
theorem coord_square (x : Euc d) : square (fun j ↦ x j)=‖x‖^2 := by
  rw [square,coord_dot,real_inner_self_eq_norm_sq]

@[expose] noncomputable def truncate (R : ℝ) (x : Euc d) : Euc d := if ‖x‖≤R then x else 0
@[expose] noncomputable def truncVec (R : ℝ) (v : ℕ → Euc d) (i : ℕ) : Vec d :=
  fun j ↦ (truncate R (v i)) j

theorem norm_truncate_le {R : ℝ} (hR : 0≤R) (x : Euc d) : ‖truncate R x‖≤R := by
  unfold truncate; split_ifs with h <;> simp_all
theorem norm_truncate_le_norm (R : ℝ) (x : Euc d) : ‖truncate R x‖≤‖x‖ := by
  unfold truncate; split_ifs <;> simp
theorem truncVec_cap {R : ℝ} (hR : 0≤R) (v : ℕ → Euc d) (i : ℕ) :
    square (truncVec R v i) ≤ R^2 := by
  change square (fun j ↦ truncate R (v i) j) ≤ _
  rw [coord_square]; gcongr; exact norm_truncate_le hR _

/-- Two capped factors give one R², times the *original* absolute product. -/
theorem trunc_inner_square {R : ℝ} (hR : 0≤R) (x y : Euc d) :
    ⟪truncate R x,truncate R y⟫^2 ≤ R^2 * |⟪x,y⟫| := by
  unfold truncate; split_ifs with hx hy hy
  · have h := abs_real_inner_le_norm x y
    have hxy : |⟪x,y⟫|≤R^2 := h.trans (by rw [sq]; gcongr)
    nlinarith only [mul_le_mul_of_nonneg_right hxy (abs_nonneg ⟪x,y⟫),sq_abs ⟪x,y⟫]
  all_goals simp; positivity

@[expose] noncomputable def rowMass (v y : ℕ → Euc d) (k : ℕ) : ℝ :=
  ‖y k‖^2 + ∑ j ∈ range k,|⟪v j,y k⟫|
@[expose] noncomputable def crossMass (v y : ℕ → Euc d) (N : ℕ) : ℝ :=
  ∑ k ∈ range N,rowMass v y k
theorem rowMass_nonneg (v y : ℕ → Euc d) (k : ℕ) : 0≤rowMass v y k := by unfold rowMass; positivity
theorem crossMass_nonneg (v y : ℕ → Euc d) (N : ℕ) : 0≤crossMass v y N :=
  sum_nonneg fun _ _ ↦ rowMass_nonneg _ _ _

theorem trunc_response {R : ℝ} (hR : 0≤R) (v y : ℕ → Euc d) (i : ℕ) :
    quadratic (gram (R^2) (truncVec R v) i) (truncVec R y (i+1)) ≤ R^2 * rowMass v y (i+1) := by
  rw [gram_quadratic,rowMass,mul_add]
  apply add_le_add
  · change R^2*square (fun j ↦ truncate R (y (i+1)) j) ≤ _
    rw [coord_square]; gcongr; exact norm_truncate_le_norm _ _
  · rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ range i, R^2*|⟪v j,y (i+1)⟫| := by
        apply sum_le_sum; intro j _
        change ((fun k ↦ truncate R (v j) k) ⬝ᵥ (fun k ↦ truncate R (y (i+1)) k))^2 ≤ _
        rw [coord_dot]; exact trunc_inner_square hR _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ ↦ by positivity)

/-- The determinant sum runs over the full chronological Gram sequence; only
the adjacent pairs actually in one grid are on the left side. The mass on
the right is exactly the trace term plus all strictly earlier cross-products. -/
theorem consecutive_pairs {R : ℝ} (hR : 0<R) (hd : 0<d) (v y : ℕ → Euc d) (N : ℕ)
    (I : Finset ℕ) (hI : ∀ i∈I, i+1<N) :
    (∑ i ∈ I,|⟪truncate R (v i),truncate R (y (i+1))⟫|) ≤
      Real.sqrt (2*d*Real.log (1+N/d)) * Real.sqrt (R^2*crossMass v y N) := by
  let A := gram (R^2) (truncVec R v)
  let q (i : ℕ) := leverage (A i) (truncVec R v i)
  let p (i : ℕ) := quadratic (A i) (truncVec R y (i+1))
  have hA (i : ℕ) : (A i).PosDef := gram_pos (sq_pos_of_pos hR) _ _
  have hq (i : ℕ) : 0≤q i := quadratic_nonneg (hA i).inv.posSemidef _
  have hp (i : ℕ) : 0≤p i := quadratic_nonneg (hA i).posSemidef _
  have hqsum : (∑ i ∈ I,q i) ≤ 2*d*Real.log (1+N/d) :=
    (sum_le_sum_of_subset_of_nonneg (fun i hi ↦ mem_range.mpr (Nat.lt_of_succ_lt (hI i hi)))
      (fun i _ _ ↦ hq i)).trans (elliptical_potential (sq_pos_of_pos hR) hd _ N (fun i _ ↦ truncVec_cap hR.le v i))
  have him : I.image Nat.succ ⊆ range N := by
    intro k hk; obtain ⟨i,hi,rfl⟩ := mem_image.mp hk; exact mem_range.mpr (hI i hi)
  have hmass : (∑ i ∈ I,rowMass v y (i+1)) ≤ crossMass v y N := by
    calc
      _ = ∑ k ∈ I.image Nat.succ,rowMass v y k := (sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg him (fun i _ _ ↦ rowMass_nonneg _ _ _)
  have hpsum : (∑ i ∈ I,p i) ≤ R^2 * crossMass v y N := by
    calc
      _ ≤ ∑ i ∈ I,R^2*rowMass v y (i+1) := sum_le_sum (fun i _ ↦ trunc_response hR.le v y i)
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ I, Real.sqrt (q i)*Real.sqrt (p i) := by
      apply sum_le_sum; intro i _
      rw [← Real.sqrt_mul (hq i)]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,← coord_dot]
      exact weighted_cauchy (hA i) _ _
    _ ≤ _ := (Real.sum_sqrt_mul_sqrt_le I hq hp).trans (by gcongr)
end LastIterate.Refinement
