module
public import LastIterate.Refinement.SeparatedLags
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Set Finset MeasureTheory Real
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n d : ℕ} {G : Filtration ℕ mΩ}
namespace GridRecords
@[expose] noncomputable def live (J : GridRecords G n) (w : Ω) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun N ↦ w∈J.started N)
theorem mem_live (J : GridRecords G n) (w : Ω) (N : ℕ) : N∈J.live w ↔ (1≤N ∧ N≤n) ∧ w∈J.started N := by simp [live]

theorem earlier_eq (J : GridRecords G n) {w : Ω} (hsep : separated (J.live w)) {N : ℕ} (hN : N∈J.live w) :
    (Finset.Icc (2*N) n).filter (fun M ↦ w∈J.started M) = (J.live w).filter (fun M ↦ N<M) := by
  have hn := (J.mem_live w N).mp hN
  ext M; simp only [mem_filter,Finset.mem_Icc,J.mem_live]
  constructor
  · rintro ⟨⟨hl,hu⟩,hs⟩; exact ⟨⟨⟨by omega,hu⟩,hs⟩,by omega⟩
  · rintro ⟨⟨⟨hl,hu⟩,hs⟩,hlt⟩; exact ⟨⟨hsep N hN M ((J.mem_live w M).mpr ⟨⟨hl,hu⟩,hs⟩) hlt,hu⟩,hs⟩

theorem preceding_eq (J : GridRecords G n) (V : ℕ → Ω → Euc d) {w : Ω}
    (hsep : separated (J.live w)) {N : ℕ} (hN : N∈J.live w) :
    J.preceding V N w = ∑ M ∈ (J.live w).filter (fun M ↦ N<M),(sqrt M)⁻¹ • V M w := by
  rw [← J.earlier_eq hsep hN]
  simp [preceding,((J.mem_live w N).mp hN).2,sum_filter,Set.indicator_apply]

theorem terminal_coefficient (J : GridRecords G n) {w : Ω}
    (hsep : separated (J.live w)) {N : ℕ} (hN : N∈J.live w) :
    (∑ M ∈ (J.live w).filter (fun M ↦ N<M),(sqrt (M:ℝ))⁻¹) ≤ 3/sqrt N :=
  larger_lags_inverse _ (fun i hi j hj ↦ hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    ((J.mem_live w N).mp hN).1.1 (fun M hm ↦ hsep N hN M (mem_filter.mp hm).1 (mem_filter.mp hm).2)

theorem terminal_noise_bound (J : GridRecords G n) (X : ℕ → Ω → Euc d) {w : Ω} (hsep : separated (J.live w))
    {N : ℕ} (hN : N∈J.live w) (Y : Euc d) :
    |⟪J.preceding (fun _ u ↦ X n u-X (n-N) u) N w,Y⟫| ≤ (3/sqrt N)*‖X n w-X (n-N) w‖*‖Y‖ := by
  rw [J.preceding_eq _ hsep hN,← Finset.sum_smul,real_inner_smul_left,abs_mul]
  rw [abs_of_nonneg (sum_nonneg (s:=(J.live w).filter (fun M ↦ N<M)) (fun i _ ↦ inv_nonneg.mpr (sqrt_nonneg (i:ℝ))))]
  rw [mul_assoc]
  exact mul_le_mul (J.terminal_coefficient hsep hN) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
end GridRecords

/-- Negative pairwise self-products are bounded pathwise by half the sum
of the squared individual norms; no independence assumption on rows. -/
theorem pair_self_lower (S : Finset ℕ) (v : ℕ → Euc d) :
    -(∑ N∈S, ∑ M∈S.filter (fun M ↦ N<M), ⟪v M,v N⟫) ≤ (∑ N∈S,‖v N‖^2)/2 := by
  have hsq : (∑ i∈S,‖v i‖^2)+2*(∑ i∈S,∑ j∈S.filter (fun j ↦ i<j),⟪v j,v i⟫) = ‖∑ i∈S,v i‖^2 := by
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert m S hmax ih =>
      have hnot : m∉S := fun hm ↦ (hmax _ hm).false
      have hfirst : (insert m S).filter (fun j ↦ m<j)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hmem,hlt⟩ := mem_filter.mp hj
        rcases Finset.mem_insert.mp hmem with rfl|hh
        · exact hlt.false
        · exact hlt.asymm (hmax _ hh)
      have hrow (i : ℕ) (hi : i∈S) : (insert m S).filter (fun j ↦ i<j) = insert m (S.filter (fun j ↦ i<j)) := by simp [filter_insert,hmax i hi]
      have hrows : (∑ i∈S,∑ j∈(insert m S).filter (fun j ↦ i<j),⟪v j,v i⟫) =
          (∑ i∈S,⟪v m,v i⟫) + ∑ i∈S,∑ j∈S.filter (fun j ↦ i<j),⟪v j,v i⟫ := by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro i hi; rw [hrow i hi,sum_insert (by simp [hnot])]
      rw [sum_insert hnot,sum_insert hnot,sum_insert hnot,norm_add_sq_real,hfirst,sum_empty,zero_add,hrows,inner_sum]
      linarith only [ih]
  linarith only [hsq,sq_nonneg ‖∑ i∈S,v i‖]
end LastIterate.Refinement
