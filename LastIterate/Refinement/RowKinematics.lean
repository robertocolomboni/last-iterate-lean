module
public import LastIterate.Refinement.SignedPairs
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Finset Real Set MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
variable {d : ℕ}

theorem ramp_partial (U : ℕ → Euc d) (u k : ℕ) :
    (∑ j∈range k,(min (j+1) u:ℕ) • (U j-U (j+1))) =
      (∑ j∈range (min k u), U j)-(min k u:ℕ) • U k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    by_cases h : k<u
    · rw [min_eq_left h.le,min_eq_left h]
      rw [sum_range_succ]; simp only [add_nsmul,one_nsmul,nsmul_sub]
      abel
    · have hle := Nat.le_of_not_gt h
      rw [min_eq_right hle,min_eq_right (show u≤k+1 by omega),nsmul_sub]
      abel

@[expose] noncomputable def rowWeight (N : ℕ) : ℝ := ∑ j∈range N,runningWeight N j

theorem row_weight_bounds {N : ℕ} (hp : 0<N) : (N:ℝ)/2 ≤ rowWeight N ∧ rowWeight N ≤ N := by
  let u := (N+1)/2
  have hu : 0<u := by dsimp [u]; omega
  have up := sum_le_sum (s:=range N) (fun j _ ↦ (min_le_left 1 (((j+1:ℕ):ℝ)/(u:ℝ))))
  have hpw (j : ℕ) : (if j<u-1 then (0:ℝ) else 1)≤runningWeight N j := by
    change _ ≤ min 1 (((j+1:ℕ):ℝ)/(u:ℝ)); split_ifs with h
    · positivity
    · apply le_min le_rfl; apply (le_div_iff₀ (Nat.cast_pos.mpr hu)).mpr; rw [one_mul]; exact_mod_cast (show u≤j+1 by omega)
  have hsum := sum_le_sum (s:=range N) (fun j _ ↦ hpw j)
  have he : (range N).filter (fun j ↦ ¬j<u-1)=Finset.Ico (u-1) N := by ext j; simp; omega
  have he' : (∑ j∈range N,if j<u-1 then (0:ℝ) else 1)=(N-(u-1):ℕ) := by
    rw [← Nat.card_Ico (a:=u-1) (b:=N),← he]
    calc
      _ = ∑ j∈(range N).filter (fun j ↦ ¬j<u-1),(1:ℝ) := by
        rw [sum_filter]; apply sum_congr rfl; intro j _; by_cases h : j<u-1 <;> simp [h]
      _ = _ := by simp
  rw [he'] at hsum
  constructor
  · refine le_trans ?_ hsum
    have hn : N≤2*(N-(u-1)) := by dsimp [u]; omega
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show N≤(N-(u-1))*2 by omega))
  · simpa [rowWeight,runningWeight,u] using up

theorem ramp_eq {N : ℕ} (hN : 0<N) (j : ℕ) :
    runningWeight N j = (((N+1)/2:ℕ):ℝ)⁻¹ * ((min (j+1) ((N+1)/2):ℕ):ℝ) := by
  let u := (N+1)/2
  have hu : 0<(u:ℝ) := Nat.cast_pos.mpr (by dsimp [u]; omega)
  change min 1 (((j+1:ℕ):ℝ)/(u:ℝ))= (u:ℝ)⁻¹*(min (j+1) u : ℕ)
  by_cases h : j+1≤u
  · rw [min_eq_left h,min_eq_right ((div_le_one hu).mpr (by exact_mod_cast h)),div_eq_inv_mul]
  · rw [min_eq_right (by omega : u≤j+1),min_eq_left ((one_le_div hu).mpr (by exact_mod_cast (show u≤j+1 by omega))),inv_mul_cancel₀ hu.ne']

theorem ramp_motion (U : ℕ → Euc d) {N : ℕ} (hN : 0<N) :
    (∑ j∈range N,runningWeight N j • (U j-U (j+1))) =
      ((((N+1)/2:ℕ):ℝ)⁻¹ • ∑ j∈range ((N+1)/2), U j)-U N := by
  let u := (N+1)/2
  have hu : 0<(u:ℝ) := Nat.cast_pos.mpr (by dsimp [u]; omega)
  have huu : u≤N := by dsimp [u]; omega
  have he := congrArg ((u:ℝ)⁻¹ • ·) (ramp_partial U u N)
  rw [min_eq_right huu,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hu.ne',one_smul] at he
  refine Eq.trans ?_ he
  rw [smul_sum]
  apply sum_congr rfl; intro j _
  rw [ramp_eq hN,mul_smul,Nat.cast_smul_eq_nsmul]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {G : Filtration ℕ mΩ} {P : Measure Ω} {n : ℕ}
/-- Exact algebraic identity, not a population-support or moment assumption. -/
theorem ramp_conditional_motion (X : ℕ → Ω → Euc d) {N : ℕ} (hp : 0<N) (hN : N≤n) (w : Ω) :
    (∑ j∈range N,runningWeight N j • P[motionStep X (n-N+j) | G (n-N+j)] w) =
      sqrt N • lagResidual G P X n N w := by
  have hr := ramp_motion (fun j ↦ X (n-N+j) w) hp
  have he j : P[motionStep X (n-N+j) | G (n-N+j)] w =
      innovation G P X (n-N+j) w+(X (n-N+j) w-X (n-N+(j+1)) w) := by
    simp [innovation,motionStep,Nat.add_assoc]
  have hroot := (sqrt_pos.mpr (Nat.cast_pos.mpr hp : (0:ℝ)<N)).ne'
  simp_rw [he,smul_add,sum_add_distrib]
  rw [hr]
  simp [lagResidual,lagVector,noiseMean,GridRecords.meanStart,smul_sub,smul_smul,hroot,Nat.sub_add_cancel hN]
  abel
end LastIterate.Refinement
