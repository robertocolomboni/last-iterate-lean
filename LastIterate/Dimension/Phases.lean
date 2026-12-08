module
public import LastIterate.Dimension.Slopes
import Mathlib.Tactic.Module

/-! Within-phase score calculations underlying (21)–(22). An even point
uses a_j, and the immediately following point uses b_j. -/
public section
namespace LastIterate.Dimension
open Real
open scoped BigOperators InnerProductSpace
noncomputable section
variable {k : ℕ}

theorem eps_pos (i : Fin k) : 0<eps i := sq_pos_of_pos (rootEps_pos i)
theorem eps_separated {i j : Fin k} (h : i<j) : 2*eps i≤eps j := by
  have hd := decay_anti (show 1≤j.val-i.val by omega)
  have hd' : decay (j.val-i.val)≤1/10 := by simpa only [decay,pow_one] using hd
  have hl := root_ratio h.le
  have hw : rootEps i≤rootEps j/10 := by nlinarith only [hl,mul_le_mul_of_nonneg_left hd' (rootEps_pos j).le]
  have hh : (rootEps i)^2≤(rootEps j/10)^2 := pow_le_pow_left₀ (rootEps_pos _).le hw 2
  change 2*(rootEps i)^2≤(rootEps j)^2
  nlinarith only [hh,sq_nonneg (rootEps j)]

theorem dir_indep : LinearIndependent ℝ (direction (k := k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let C : Index k → ℝ := Sum.elim (fun j ↦ c (.inl j)-c (.inr j)) (fun j ↦ c (.inr j)*rootEps j)
  have he : ∑ j,C j • basisVectors k j=0 := by
    rw [Fintype.sum_sum_type] at h ⊢
    simp only [direction,Sum.elim_inl,Sum.elim_inr,a,b,w,smul_sub,Finset.sum_sub_distrib,smul_smul] at h
    simp only [C,Sum.elim_inl,Sum.elim_inr,sub_smul,Finset.sum_sub_distrib]
    linear_combination (norm := abel) h
  have hc := Fintype.linearIndependent_iff.mp (vectors_indep k) C he
  have hb (j : Fin k) : c (.inr j)=0 :=
    (mul_eq_zero.mp (show c (.inr j)*rootEps j=0 from hc (.inr j))).resolve_right (rootEps_pos j).ne'
  cases i with
  | inr j => exact hb j
  | inl j => simpa only [C,Sum.elim_inl,hb,sub_zero] using hc (.inl j)

@[expose] def paired (x : CoreSpace k) (j : Fin k) (r : ℕ) := x-(r:ℝ) • w j
@[expose] def half (x : CoreSpace k) (j : Fin k) (r : ℕ) := paired x j r-a j
theorem half_step (x : CoreSpace k) (j : Fin k) (r : ℕ) : half x j r-b j=paired x j (r+1) := by
  simp [half,paired,b,add_smul]; abel

structure PhaseInput (j : Fin k) (x : CoreSpace k) : Prop where
  upper_a : ∀ i, ⟪a i,x⟫_ℝ≤j.val/4
  upper_b : ∀ i, ⟪b i,x⟫_ℝ≤j.val/4
  equal_a : ∀ i, j ≤ i → ⟪a i,x⟫_ℝ=j.val/4
  equal_b : ∀ i, j ≤ i → ⟪b i,x⟫_ℝ=j.val/4

theorem paired_a (j : Fin k) {x : CoreSpace k} (hx : PhaseInput j x) (r : ℕ) (i : Fin k) :
    ⟪a i,paired x j r⟫_ℝ ≤ j.val/4+r*eps j ∧
    (j ≤ i → ⟪a i,paired x j r⟫_ℝ=j.val/4+r*eps j) := by
  rw [paired,inner_sub_right,real_inner_smul_right,aw]
  by_cases hi : j ≤ i
  · simp [hi,hx.equal_a i hi]
  · simp only [ite_eq_right hi,mul_zero,sub_zero]
    exact ⟨(hx.upper_a i).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) (eps_pos j).le)),
      fun h ↦ (hi h).elim⟩

theorem paired_b (j : Fin k) {x : CoreSpace k} (hx : PhaseInput j x) (r : ℕ) (i : Fin k) :
    ⟪b i,paired x j r⟫_ℝ ≤ j.val/4+r*eps j ∧
    (j < i → ⟪b i,paired x j r⟫_ℝ=j.val/4+r*eps j) := by
  rw [paired,inner_sub_right,real_inner_smul_right,bw]
  rcases lt_trichotomy i j with hi|rfl|hi
  · simp only [ite_eq_left hi]
    exact ⟨by nlinarith only [hx.upper_b i,mul_le_mul_of_nonneg_left (eps_separated hi) (Nat.cast_nonneg r)],
      fun h ↦ (hi.not_gt h).elim⟩
  · simp only [lt_irrefl,ite_false,ite_true,false_implies, and_true,hx.equal_b i le_rfl]
    nlinarith only [mul_nonneg (Nat.cast_nonneg r) (eps_pos i).le]
  · simp [hi,not_lt.mpr hi.le,hi.ne',hx.equal_b i hi.le]

theorem half_b_self (j : Fin k) {x : CoreSpace k} (hx : PhaseInput j x) (r : ℕ) :
    ⟪b j,half x j r⟫_ℝ=j.val/4+1-2*((r:ℝ)+1)*eps j := by
  rw [half,paired,inner_sub_right,inner_sub_right,real_inner_smul_right,bw,real_inner_comm (a j) (b j),ab]
  simp [hx.equal_b j le_rfl]; ring

theorem phase_active (j : Fin k) {x : CoreSpace k} (hx : PhaseInput j x) {r : ℕ} (hr : r<repeats j) :
    (∀ v : Index k, ⟪direction v,paired x j r⟫_ℝ≤⟪a j,paired x j r⟫_ℝ) ∧
    (0≤⟪a j,paired x j r⟫_ℝ) ∧
    (∀ v : Index k, ⟪direction v,half x j r⟫_ℝ≤⟪b j,half x j r⟫_ℝ) ∧
    (0≤⟪b j,half x j r⟫_ℝ) := by
  have hcap : ((r:ℝ)+1)*eps j≤1/4 := by
    rw [← repeats_eps j]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (eps_pos j).le
  have hsmall : (r:ℝ)*eps j≤1/4 := by linarith only [hcap,eps_pos j]
  rw [(paired_a j hx r j).2 le_rfl, half_b_self j hx]
  refine ⟨?_,add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg r) (eps_pos j).le),?_,
    by nlinarith only [hcap,Nat.cast_nonneg (α := ℝ) j.val]⟩
  · rintro (i|i)
    · exact (paired_a j hx r i).1
    · exact (paired_b j hx r i).1
  · rintro (i|i)
    · change ⟪a i,paired x j r-a j⟫_ℝ≤_
      rw [inner_sub_right,aa]
      have hcoef : 0 ≤ (if i=j then 1-3*eps i else 0) := by split <;> linarith only [eps_le i]
      linarith only [hcoef,(paired_a j hx r i).1,hsmall,hcap]
    · by_cases hi : i=j
      · subst i; exact (half_b_self j hx r).le
      change ⟪b i,paired x j r-a j⟫_ℝ≤_
      rw [inner_sub_right,real_inner_comm (a j) (b i),ab]
      have hprior := (paired_b j hx r i).1
      by_cases hlt : j < i
      · simp only [ite_eq_left hlt]; linarith only [hprior,hsmall,hcap]
      · simp only [ite_eq_right hlt,ite_eq_right (Ne.symm hi)]
        linarith only [hprior,hsmall,hcap,eps_le i]

end
end LastIterate.Dimension
