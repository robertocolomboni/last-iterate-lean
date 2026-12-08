module
public import LastIterate.Refinement.TerminalReplacement
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open MeasureTheory Set Finset Real
open scoped BigOperators RealInnerProductSpace

@[expose] def separated (S : Finset ℕ) : Prop := ∀ i∈S,∀ j∈S,i<j → 2*i≤j

theorem sqrt_separated {i j : ℕ} (h : 2*i≤j) : 4*sqrt (i:ℝ)≤3*sqrt (j:ℝ) := by
  have h' : 2*(i:ℝ)≤j := by exact_mod_cast h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [sq_sqrt (Nat.cast_nonneg i (α:=ℝ)),sq_sqrt (Nat.cast_nonneg j (α:=ℝ)),h',Nat.cast_nonneg i (α:=ℝ)]

theorem larger_lags_inverse (S : Finset ℕ) (hsep : separated S) {N : ℕ} (hN : 0<N)
    (h : ∀ M∈S,2*N≤M) : (∑ M ∈ S,(sqrt (M:ℝ))⁻¹) ≤ 3/sqrt (N:ℝ) := by
  induction S using Finset.induction_on_min generalizing N with
  | empty => simp; positivity
  | insert m S hmin ih =>
    have hm : m∉S := fun hm ↦ (hmin m hm).false
    have hmn := h m (mem_insert_self ..)
    have hm0 : 0<m := by omega
    have hrm := sqrt_pos.mpr (Nat.cast_pos.mpr hm0 : (0:ℝ)<m)
    have hrN := sqrt_pos.mpr (Nat.cast_pos.mpr hN : (0:ℝ)<N)
    have hsum := ih (fun i hi j hj ↦ hsep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) hm0
      (fun j hj ↦ hsep m (mem_insert_self ..) j (mem_insert_of_mem hj) (hmin _ hj))
    rw [sum_insert hm]
    refine (add_le_add_right hsum _).trans ?_
    rw [inv_eq_one_div,← add_div,div_le_div_iff₀ hrm hrN]
    linarith only [sqrt_separated hmn]

theorem smaller_lags_root (S : Finset ℕ) (hsep : separated S) {N : ℕ} (h : ∀ M∈S,2*M≤N) :
    (∑ M ∈ S,sqrt (M:ℝ)) ≤ 3*sqrt (N:ℝ) := by
  induction S using Finset.induction_on_max generalizing N with
  | empty => simp
  | insert m S hmax ih =>
    have hm : m∉S := fun hm ↦ (hmax m hm).false
    have hsum := ih (fun i hi j hj ↦ hsep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (fun j hj ↦ hsep j (mem_insert_of_mem hj) m (mem_insert_self ..) (hmax _ hj))
    rw [sum_insert hm]
    linarith only [hsum,sqrt_separated (h m (mem_insert_self ..))]

@[expose] noncomputable def pairWeight (m N : ℕ) : ℝ := if N<m then sqrt (N:ℝ)/sqrt (m:ℝ) else 0
theorem weight_nonneg (m N : ℕ) : 0≤pairWeight m N := by unfold pairWeight; split_ifs <;> positivity

theorem column_weight (S : Finset ℕ) (hsep : separated S) {N : ℕ} (hn : N∈S) (hp : 0<N) :
    ∑ m ∈ S,pairWeight m N ≤ 3 := by
  let T := S.filter (fun m ↦ N<m)
  have ht : separated T := fun i hi j hj ↦ hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  have h := larger_lags_inverse T ht hp (fun m hm ↦ hsep N hn m (mem_filter.mp hm).1 (mem_filter.mp hm).2)
  have hroot := sqrt_pos.mpr (Nat.cast_pos.mpr hp : (0:ℝ)<N)
  calc
    _ = sqrt (N:ℝ)*∑ m∈T,(sqrt (m:ℝ))⁻¹ := by simp [T,pairWeight,mul_sum,sum_filter,div_eq_mul_inv]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h hroot.le).trans_eq (by field_simp)

theorem row_weight (S : Finset ℕ) (hsep : separated S) {m : ℕ} (hm : m∈S) (hp : 0<m) :
    ∑ N ∈ S,pairWeight m N ≤ 3 := by
  let T := S.filter (fun N ↦ N<m)
  have ht : separated T := fun i hi j hj ↦ hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  have h := smaller_lags_root T ht (fun N hN ↦ hsep N (mem_filter.mp hN).1 m hm (mem_filter.mp hN).2)
  have hroot := sqrt_pos.mpr (Nat.cast_pos.mpr hp : (0:ℝ)<m)
  calc
    _ = (∑ N∈T,sqrt (N:ℝ))/sqrt (m:ℝ) := by
      simp only [T,pairWeight,sum_div,sum_filter]; apply sum_congr rfl; intro i _; split_ifs <;> simp
    _ ≤ _ := (div_le_iff₀ hroot).mpr h

/-- All earlier/later negative parts are charged to the two rows once per
unit of geometrically summable weight; no cardinality-squared loss. -/
theorem absolute_from_signed (S : Finset ℕ) (hsep : separated S) (hpos : ∀ i ∈ S, 0 < i)
    (C E : ℕ → ℝ) (hC : ∀ i∈S,0≤C i) (hE : ∀ i∈S,0≤E i) (x : ℕ → ℕ → ℝ)
    (hx : ∀ N∈S,∀ m∈S,-pairWeight m N*(C m+E N)≤x m N) :
    (∑ N∈S,∑ m∈S,|x m N|) ≤ (∑ N∈S,∑ m∈S,x m N)+6*∑ i∈S,(C i+E i) := by
  have hpoint N (hN : N∈S) m (hm : m∈S) : |x m N| ≤ x m N+2*(pairWeight m N*C m+pairWeight m N*E N) := by
    have hh := hx N hN m hm
    have h1 := mul_nonneg (weight_nonneg m N) (hC _ hm)
    have h2 := mul_nonneg (weight_nonneg m N) (hE _ hN)
    exact abs_le.mpr ⟨by linarith only [hh],by linarith only [h1,h2]⟩
  have hcol : (∑ N∈S,∑ m∈S,pairWeight m N*E N) ≤ 3*∑ N∈S,E N := by
    simp_rw [← sum_mul]; rw [mul_sum]
    exact sum_le_sum fun N hN ↦ mul_le_mul_of_nonneg_right (column_weight S hsep hN (hpos _ hN)) (hE _ hN)
  have hrow : (∑ N∈S,∑ m∈S,pairWeight m N*C m) ≤ 3*∑ m∈S,C m := by
    rw [sum_comm]; simp_rw [← sum_mul]; rw [mul_sum]
    exact sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (row_weight S hsep hm (hpos _ hm)) (hC _ hm)
  have h := sum_le_sum (s:=S) (fun N hN ↦ sum_le_sum (s:=S) (fun m hm ↦ hpoint N hN m hm))
  simp only [sum_add_distrib,← mul_sum] at h ⊢
  linarith only [h,hcol,hrow]
end LastIterate.Refinement
