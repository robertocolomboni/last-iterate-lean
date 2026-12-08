module
public import LastIterate.Refinement.SignedPairs
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement.GridRecords
open Finset Real Set MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n d : ℕ} {G : Filtration ℕ mΩ}
variable {P : Measure Ω} [IsProbabilityMeasure P]
theorem conditional_abs_signed_pairs (J : GridRecords G n) (X : ℕ → Ω → Euc d)
    (hXm : ∀ i≤n,Measurable[G i] (X i)) (hX : ∀ i≤n,MemLp (X i) 2 P)
    (hsep : ∀ w,separated (J.live w))
    (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w : WithTop ℕ)))
    (hstart : ∀ s w M,M∈J.grid s w → τ w≤s) :
    ∀ᵐ w ∂P, |P[fun u ↦ rowPairs (J.live u) (fun M N ↦ ⟪lagVector X n M u,noiseMean G P X n N u⟫) | hτ.measurableSpace] w|
      ≤ P[fun u ↦ ∑ N∈J.live u,terminalCost G P X n N u | hτ.measurableSpace] w := by
  let S := Finset.Icc 1 n
  let U N w := ⟪J.preceding (fun M u ↦ X n u-meanStart X n M u) N w,noiseMean G P X n N w⟫
  let V N w := ⟪J.preceding (fun _ u ↦ X n u-X (n-N) u) N w,noiseMean G P X n N w⟫
  let T N := (J.started N).indicator (terminalCost G P X n N)
  have hU N (hh : N∈S) : Integrable (U N) P := signed_inner_integrable
    (J.preceding_memLp _ _ (fun M hm ↦ (hX n le_rfl).sub (meanStart_memLp X hX (Finset.mem_Icc.mp hm).2)))
    (noiseMean_memLp X hX (Finset.mem_Icc.mp hh).2)
  have hV N (hh : N∈S) : Integrable (V N) P := signed_inner_integrable
    (J.preceding_memLp _ _ (fun _ _ ↦ (hX n le_rfl).sub (hX _ (Nat.sub_le ..)) ))
    (noiseMean_memLp X hX (Finset.mem_Icc.mp hh).2)
  have hT N (hh : N∈S) : Integrable (T N) P :=
    (terminalCost_integrable X hX (Finset.mem_Icc.mp hh).2).indicator (G.le _ _ (J.started_measurable N))
  have hcmp N (hh : N∈S) : |V N| ≤ T N := by
    intro w; by_cases h : w∈J.started N
    · simpa [T,h,terminalCost,V] using J.terminal_noise_bound X (hsep w) ((J.mem_live w N).mpr ⟨Finset.mem_Icc.mp hh,h⟩) (noiseMean G P X n N w)
    · simp [V,T,preceding,h]
  have hcond N (hh : N∈S) : ∀ᵐ w ∂P,|P[U N | hτ.measurableSpace] w| ≤ P[T N | hτ.measurableSpace] w := by
    have he := J.terminal_signed_replacement X hXm hX τ hτ hstart N (Finset.mem_Icc.mp hh).2
    have hz := (abs_condExp_ae_le_condExp_abs (m:=hτ.measurableSpace) (μ:=P) (V N)).trans
      (condExp_mono (hV N hh).abs (hT N hh) (.of_forall (hcmp N hh)))
    filter_upwards [he,hz] with w h1 h2; change P[U N | hτ.measurableSpace] w=P[V N | hτ.measurableSpace] w at h1
    rw [h1]; exact h2
  have hu : (fun w ↦ rowPairs (J.live w) (fun M N ↦ ⟪lagVector X n M w,noiseMean G P X n N w⟫))=∑ N∈S,U N := by
    ext w; simpa [U,Finset.sum_apply,S] using J.signed_noise_eq X _ w (hsep w)
  have ht : (fun w ↦ ∑ N∈J.live w,terminalCost G P X n N w)=∑ N∈S,T N := by
    ext w; simpa [T,Finset.sum_apply,S] using J.live_sum_fixed (terminalCost G P X n) w
  rw [hu,ht]
  filter_upwards [condExp_finsetSum hU hτ.measurableSpace,condExp_finsetSum hT hτ.measurableSpace,
    ae_all_iff.mpr (fun N ↦ ae_all_iff.mpr (hcond N))] with w h1 h2 hw
  rw [h1,h2,Finset.sum_apply,Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i hi ↦ hw i hi))
end LastIterate.Refinement.GridRecords
