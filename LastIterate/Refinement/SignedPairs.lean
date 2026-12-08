module
public import LastIterate.Refinement.DistinctRows
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Finset Real Set MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n d : ℕ} {G : Filtration ℕ mΩ}
variable {P : Measure Ω} [IsProbabilityMeasure P]

@[expose] noncomputable def lagVector (X : ℕ → Ω → Euc d) (n N : ℕ) (w : Ω) : Euc d :=
  (sqrt N)⁻¹ • (X n w-GridRecords.meanStart X n N w)
@[expose] noncomputable def lagResidual (G : Filtration ℕ mΩ) (P : Measure Ω)
    (X : ℕ → Ω → Euc d) (n N : ℕ) (w : Ω) : Euc d := noiseMean G P X n N w-lagVector X n N w
@[expose] noncomputable def terminalCost (G : Filtration ℕ mΩ) (P : Measure Ω)
    (X : ℕ → Ω → Euc d) (n N : ℕ) (w : Ω) : ℝ :=
  (3/sqrt N)*‖X n w-X (n-N) w‖*‖noiseMean G P X n N w‖

omit [IsProbabilityMeasure P] in
theorem lagVector_memLp (X : ℕ → Ω → Euc d) (hX : ∀ i≤n,MemLp (X i) 2 P) {N : ℕ} (hN : N≤n) :
    MemLp (lagVector X n N) 2 P :=
  ((hX _ le_rfl).sub (GridRecords.meanStart_memLp X hX hN)).const_smul (sqrt (N:ℝ))⁻¹
omit [IsProbabilityMeasure P] in
theorem terminalCost_integrable (X : ℕ → Ω → Euc d) (hX : ∀ i≤n,MemLp (X i) 2 P) {N : ℕ} (hN : N≤n) :
    Integrable (terminalCost G P X n N) P := by
  change Integrable (fun w ↦ (3/sqrt N)*‖X n w-X (n-N) w‖*‖noiseMean G P X n N w‖) P
  simpa [terminalCost,mul_assoc] using
    (((hX n le_rfl).sub (hX (n-N) (Nat.sub_le ..))).norm.integrable_mul (noiseMean_memLp (G:=G) X hX hN).norm).const_mul (3/sqrt N)
namespace GridRecords
theorem live_sum_fixed (J : GridRecords G n) (F : ℕ → Ω → ℝ) (w : Ω) :
    (∑ N∈J.live w,F N w)=∑ N∈Finset.Icc 1 n,(J.started N).indicator (F N) w := by
  simp [live,sum_filter,indicator_apply]
omit [IsProbabilityMeasure P] in
theorem live_integrable (J : GridRecords G n) (F : ℕ → Ω → ℝ)
    (hF : ∀ N∈Finset.Icc 1 n,Integrable (F N) P) :
    Integrable (fun w ↦ ∑ N∈J.live w,F N w) P := by
  simp_rw [J.live_sum_fixed]
  exact integrable_finsetSum _ (fun N hN ↦ (hF N hN).indicator (G.le _ _ (J.started_measurable N)))

/-- Convert the selected chronological signed double sum to the deterministic
lag array carrying the exact all-opened indicators. -/
theorem signed_noise_eq (J : GridRecords G n) (X : ℕ → Ω → Euc d) (Z : ℕ → Euc d) (w : Ω)
    (hsep : separated (J.live w)) :
    rowPairs (J.live w) (fun M N ↦ ⟪lagVector X n M w,Z N⟫)
      =∑ N∈Finset.Icc 1 n,⟪J.preceding (fun M u ↦ X n u-meanStart X n M u) N w,Z N⟫ := by
  unfold rowPairs
  conv_lhs => rw [show J.live w=(Finset.Icc 1 n).filter (fun N ↦ w∈J.started N) from rfl]
  rw [sum_filter]
  apply sum_congr rfl; intro N hN
  by_cases hs : w∈J.started N
  · have hh := (J.mem_live w N).mpr ⟨Finset.mem_Icc.mp hN,hs⟩
    rw [J.preceding_eq _ hsep hh,sum_inner]; simp [hs,lagVector,live]
  · simp [hs,preceding]

theorem conditional_signed_pairs (J : GridRecords G n) (X : ℕ → Ω → Euc d)
    (hXm : ∀ i≤n,Measurable[G i] (X i)) (hX : ∀ i≤n,MemLp (X i) 2 P)
    (hsep : ∀ w,separated (J.live w))
    (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w : WithTop ℕ)))
    (hstart : ∀ s w M,M∈J.grid s w → τ w≤s) :
    P[fun w ↦ rowPairs (J.live w) (fun M N ↦ ⟪lagVector X n M w,noiseMean G P X n N w⟫) | hτ.measurableSpace]
      ≤ᵐ[P] P[fun w ↦ ∑ N∈J.live w,terminalCost G P X n N w | hτ.measurableSpace] := by
  let S := Finset.Icc 1 n
  let U N w := ⟪J.preceding (fun M u ↦ X n u-meanStart X n M u) N w,noiseMean G P X n N w⟫
  let V N w := ⟪J.preceding (fun _ u ↦ X n u-X (n-N) u) N w,noiseMean G P X n N w⟫
  let T N := (J.started N).indicator (terminalCost G P X n N)
  have hU N (hh : N∈S) : Integrable (U N) P := signed_inner_integrable
    (J.preceding_memLp _ _ (fun M hm ↦ (hX n le_rfl).sub (meanStart_memLp X hX (Finset.mem_Icc.mp hm).2)))
    (noiseMean_memLp X hX (Finset.mem_Icc.mp hh).2)
  have hV N (hh : N∈S) : Integrable (V N) P := signed_inner_integrable
    (J.preceding_memLp _ _ (fun _ _ ↦ (hX n le_rfl).sub (hX _ (Nat.sub_le ..))))
    (noiseMean_memLp X hX (Finset.mem_Icc.mp hh).2)
  have hT N (hh : N∈S) : Integrable (T N) P :=
    (terminalCost_integrable X hX (Finset.mem_Icc.mp hh).2).indicator (G.le _ _ (J.started_measurable N))
  have hcmp N (hh : N∈S) : V N≤ T N := by
    intro w; by_cases h : w∈J.started N
    · have hl := (J.mem_live w N).mpr ⟨Finset.mem_Icc.mp hh,h⟩
      exact (le_abs_self _).trans (by simpa [T,h,terminalCost,V] using J.terminal_noise_bound X (hsep w) hl (noiseMean G P X n N w))
    · simp [V,T,preceding,h]
  have hcond N (hh : N∈S) : P[U N | hτ.measurableSpace] ≤ᵐ[P] P[T N | hτ.measurableSpace] :=
    (J.terminal_signed_replacement X hXm hX τ hτ hstart N (Finset.mem_Icc.mp hh).2).le.trans
      (condExp_mono (hV N hh) (hT N hh) (.of_forall (hcmp N hh)))
  have hu : (fun w ↦ rowPairs (J.live w) (fun M N ↦ ⟪lagVector X n M w,noiseMean G P X n N w⟫))=∑ N∈S,U N := by
    ext w; simpa [U,Finset.sum_apply,S] using J.signed_noise_eq X _ w (hsep w)
  have ht : (fun w ↦ ∑ N∈J.live w,terminalCost G P X n N w)=∑ N∈S,T N := by
    ext w; simpa [T,Finset.sum_apply,S] using J.live_sum_fixed (terminalCost G P X n) w
  rw [hu,ht]
  refine (condExp_finsetSum hU _).le.trans ((?_: _ ≤ᵐ[P] _).trans (condExp_finsetSum hT _).symm.le)
  filter_upwards [ae_all_iff.mpr (fun N ↦ ae_all_iff.mpr (hcond N))] with w hw
  simp only [Finset.sum_apply]; exact sum_le_sum fun N hN ↦ hw N hN
end GridRecords
end LastIterate.Refinement
