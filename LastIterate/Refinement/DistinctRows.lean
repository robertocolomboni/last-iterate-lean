module
public import LastIterate.Refinement.OpeningCharge
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Finset Real
open scoped BigOperators RealInnerProductSpace Classical
variable {d : ℕ}

theorem distinct_row_test (f : Euc d → ℝ) {x center v y : Euc d} {M N ω H K C E : ℝ}
    (hM : 0<M) (hN : 0<N) (hω : 0<ω) (hv : x-center=sqrt M • v)
    (hu : f center≤H+C) (hl : K+⟪(sqrt N/ω) • y,center-x⟫-E ≤ f center) :
    (ω/N)*(sqrt N/sqrt M)*(K-H-C-E)≤⟪v,y⟫ := by
  have hc : center-x=-(sqrt M • v) := by rw [← hv,neg_sub]
  rw [hc,inner_neg_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm v y] at hl
  have h₁ : K-H-C-E ≤ ((sqrt N/ω)*sqrt M)*⟪v,y⟫ := by linarith only [hl,hu]
  have hcoeff : ((ω/N)*(sqrt N/sqrt M))*((sqrt N/ω)*sqrt M)=1 := by
    field_simp [hM.ne',hN.ne',hω.ne',(sqrt_pos.mpr hM).ne']; nlinarith only [sq_sqrt hN.le]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤(ω/N)*(sqrt N/sqrt M))).trans_eq
    (by rw [← mul_assoc,hcoeff,one_mul])

@[expose] noncomputable def rowPairs (S : Finset ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ N∈S,∑ M∈S.filter (fun M ↦ N<M),F M N

theorem rowPairs_mono {A B : Finset ℕ} (h : A⊆B) {F : ℕ→ℕ→ℝ}
    (hn : ∀ M N,0≤F M N) : rowPairs A F≤rowPairs B F := by
  unfold rowPairs
  have hs (N : ℕ) : A.filter (fun M ↦ N<M)⊆B.filter (fun M ↦ N<M) := by
    intro M hM
    exact mem_filter.mpr ⟨h (mem_filter.mp hM).1,(mem_filter.mp hM).2⟩
  calc
    _ ≤ ∑ N∈A,∑ M∈B.filter (fun M ↦ N<M),F M N :=
      sum_le_sum (fun N _ ↦ sum_le_sum_of_subset_of_nonneg (hs N) (fun M _ _ ↦ hn M N))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun N _ _ ↦ sum_nonneg (fun M _ ↦ hn M N))

/-- The signed sum can be replaced by the sum of absolute values at a
cost bounded by the row errors on each started lag. This step is
pathwise; random selection causes no dependence assumption here. -/
theorem distinct_rows_absolute (S : Finset ℕ) (hsep : separated S) (hpos : ∀ i ∈ S, 0 < i)
    (f : Euc d → ℝ) (x : Euc d) (v y center : ℕ → Euc d) (ω h C E : ℕ → ℝ)
    (hω : ∀ i ∈ S, 0 < ω i ∧ ω i ≤ i) (hC : ∀ i ∈ S, 0 ≤ C i) (hE : ∀ i ∈ S, 0 ≤ E i)
    (hv : ∀ i ∈ S, x-center i=sqrt i • v i) (hh : ∀ M∈S,∀ N∈S,N<M → h M≤h N)
    (hup : ∀ M∈S,f (center M)≤h M+C M)
    (hlow : ∀ M∈S,∀ N∈S,N<M → h N+⟪(sqrt N/ω N) • y N,center M-x⟫-E N ≤ f (center M)) :
    rowPairs S (fun M N ↦ |⟪v M,y N⟫|) ≤ rowPairs S (fun M N ↦ ⟪v M,y N⟫)+6*∑ i∈S,(C i+E i) := by
  let F M N : ℝ := if N<M then ⟪v M,y N⟫ else 0
  have hl N (hNs : N∈S) M (hMs : M∈S) : -pairWeight M N*(C M+E N) ≤ F M N := by
    by_cases ht : N<M
    · have hp : 0<(N:ℝ) := Nat.cast_pos.mpr (hpos N hNs)
      let a := sqrt (N:ℝ)/sqrt (M:ℝ)
      have ha : 0≤a := by dsimp [a]; positivity
      have hratio : ω N/(N:ℝ)≤1 := (div_le_one hp).mpr (hω _ hNs).2
      have hcoef : 0≤ω N/(N:ℝ) := div_nonneg (hω _ hNs).1.le hp.le
      have hb := distinct_row_test f (Nat.cast_pos.mpr (hpos M hMs)) hp (hω N hNs).1 (hv M hMs) (hup M hMs) (hlow M hMs N hNs ht)
      have hstep : -(C M+E N) ≤ h N-h M-C M-E N := by linarith only [hh M hMs N hNs ht]
      have hcoef' : (ω N/N)*a≤a := (mul_le_mul_of_nonneg_right hratio ha).trans_eq (one_mul _)
      have hx := mul_le_mul_of_nonneg_right hcoef' (add_nonneg (hC M hMs) (hE N hNs))
      have hy := mul_le_mul_of_nonneg_left hstep (mul_nonneg hcoef ha)
      simp only [F,pairWeight,ite_eq_left ht]
      change -(a)*(C M+E N)≤_
      change (ω N/N)*a*(h N-h M-C M-E N)≤_ at hb
      linarith only [hb,hx,hy]
    · simp [pairWeight,F,ht]
  have hc := absolute_from_signed S hsep hpos C E hC hE F hl
  simpa [rowPairs,F,sum_filter,abs_ite] using hc

end LastIterate.Refinement
