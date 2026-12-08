module
public import LastIterate.Refinement.GridCancellation
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Set Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} {G : Filtration ℕ mΩ}
variable {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem noiseMean_memLp (X : ℕ → Ω → Euc d) (hX : ∀ i≤n,MemLp (X i) 2 P) {N : ℕ} (hN : N≤n) :
    MemLp (noiseMean G P X n N) 2 P := by
  apply MemLp.const_smul (f:=fun w ↦ ∑ j ∈ Finset.range N,runningWeight N j • innovation G P X (n-N+j) w) _ (Real.sqrt N)⁻¹
  apply memLp_finsetSum; intro j hj
  exact (innovation_memLp X hX (by have := Finset.mem_range.mp hj; omega)).const_smul (runningWeight N j)

namespace GridRecords
/-- A selected sum over *all* earlier started lags, not only finally accepted
comparisons. It is linear in its vector summands. -/
@[expose] noncomputable def preceding (J : GridRecords G n) (V : ℕ → Ω → Euc d) (N : ℕ) : Ω → Euc d :=
  (J.started N).indicator fun w ↦ ∑ M ∈ Finset.Icc (2*N) n,
    (J.started M).indicator (fun u ↦ (Real.sqrt M)⁻¹ • V M u) w

theorem preceding_add (J : GridRecords G n) (U V : ℕ → Ω → Euc d) (N : ℕ) (w : Ω) :
    J.preceding (fun i u ↦ U i u+V i u) N w=J.preceding U N w+J.preceding V N w := by
  classical
  by_cases hn : w∈J.started N
  · simp only [preceding,indicator_of_mem hn,← sum_add_distrib]
    apply sum_congr rfl; intro M _; by_cases hm : w∈J.started M <;> simp [hm,smul_add]
  · simp [preceding,hn]

omit [IsProbabilityMeasure P] in
theorem preceding_memLp (J : GridRecords G n) (V : ℕ → Ω → Euc d) (N : ℕ)
    (hi : ∀ M∈Finset.Icc (2*N) n,MemLp (V M) 2 P) : MemLp (J.preceding V N) 2 P := by
  apply MemLp.indicator (G.le _ _ (J.started_measurable N)).nullMeasurableSet
  apply memLp_finsetSum; intro M hM
  exact ((hi M hM).const_smul (Real.sqrt M)⁻¹).indicator (G.le _ _ (J.started_measurable M)).nullMeasurableSet

theorem terminal_signed_replacement (J : GridRecords G n) (X : ℕ → Ω → Euc d)
    (hXm : ∀ i≤n,Measurable[G i] (X i)) (hX : ∀ i≤n,MemLp (X i) 2 P)
    (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w : WithTop ℕ)))
    (hstart : ∀ s w M,M∈J.grid s w → τ w≤s) (N : ℕ) (hN : N≤n) :
    let V := J.preceding (fun M w ↦ X n w-meanStart X n M w) N
    let A := J.preceding (fun _ w ↦ X n w-X (n-N) w) N
    let m := noiseMean G P X n N
    P[fun w ↦ ⟪V w,m w⟫ | hτ.measurableSpace] =ᵐ[P] P[fun w ↦ ⟪A w,m w⟫ | hτ.measurableSpace] := by
  intro V A m
  let B := J.pastVector X N
  have he w : V w=A w+B w := by
    have eq := J.preceding_add (fun _ u ↦ X n u-X (n-N) u) (fun M u ↦ X (n-N) u-meanStart X n M u) N w
    simpa only [V,A,B,preceding,pastVector,sub_add_sub_cancel] using eq
  have hA : MemLp A 2 P := J.preceding_memLp _ _ (fun _ _ ↦ (hX n le_rfl).sub (hX _ (Nat.sub_le ..)))
  have hB : MemLp B 2 P := J.pastVector_memLp X hX N
  have hm : MemLp m 2 P := noiseMean_memLp X hX hN
  have eq := condExp_add (signed_inner_integrable hA hm) (signed_inner_integrable hB hm) hτ.measurableSpace
  have hzero := J.stopped_grid_cancellation X hXm hX τ hτ hstart N hN
  have heq : (fun w ↦ ⟪V w,m w⟫)=(fun w ↦ ⟪A w,m w⟫)+(fun w ↦ ⟪B w,m w⟫) := by ext w; rw [he]; exact inner_add_left ..
  rw [heq]
  refine eq.trans ?_
  filter_upwards [hzero] with w hw
  change _+P[fun u ↦ ⟪J.pastVector X N u,noiseMean G P X n N u⟫ | hτ.measurableSpace] w=_
  rw [hw,Pi.zero_apply,add_zero]
end GridRecords
end LastIterate.Refinement
