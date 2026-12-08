module
public import LastIterate.Refinement.ExpectedPairs
public import Mathlib.Probability.Process.Stopping
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Set Finset MeasureTheory
open scoped BigOperators Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} {G : Filtration ℕ mΩ}

structure GridRecords (G : Filtration ℕ mΩ) (n : ℕ) where
  grid : ℕ → Ω → Finset ℕ
  revealed : ∀ s N,MeasurableSet[G s] {w | N∈grid s w}
  within_horizon : ∀ s w N,N∈grid s w → s+N≤n

namespace GridRecords
@[expose] def started (J : GridRecords G n) (N : ℕ) : Set Ω := {w | ∃ s,N∈J.grid s w}
theorem started_eq_early (J : GridRecords G n) (N : ℕ) :
    J.started N=⋃ s ∈ Finset.range (n-N+1),{w | N∈J.grid s w} := by
  ext w; simp only [started,mem_ofPred_eq,mem_iUnion,Finset.mem_range]
  constructor
  · rintro ⟨s,h⟩; exact ⟨s,by have := J.within_horizon s w N h; omega,h⟩
  · rintro ⟨s,_,h⟩; exact ⟨s,h⟩
theorem started_measurable (J : GridRecords G n) (N : ℕ) : MeasurableSet[G (n-N)] (J.started N) := by
  rw [J.started_eq_early]
  exact .iUnion fun s ↦ .iUnion fun hs ↦ G.mono (by have := mem_range.mp hs; omega) _ (J.revealed s N)

/-- If no grid is opened before τ, a started lag was open by its own left
endpoint. No global inequality τ≤n−N is assumed. -/
theorem started_after (J : GridRecords G n) {τ : Ω → ℕ}
    (hτ : ∀ s w N,N∈J.grid s w → τ w≤s) {N : ℕ} {w : Ω} (hw : w∈J.started N) :
    τ w≤n-N := by
  obtain ⟨s,hs⟩ := hw
  have := hτ s w N hs; have := J.within_horizon s w N hs; omega

@[expose] noncomputable def meanStart (X : ℕ → Ω → Euc d) (n M : ℕ) (w : Ω) : Euc d :=
  (((M+1)/2 : ℕ):ℝ)⁻¹ • ∑ j ∈ range ((M+1)/2), X (n-M+j) w

theorem meanStart_early {M N : ℕ} (hMN : 2*N≤M) (hM : M≤n) {j : ℕ} (hj : j<(M+1)/2) :
    n-M+j<n-N := by omega

theorem meanStart_measurable (X : ℕ → Ω → Euc d) (hX : ∀ i≤n,Measurable[G i] (X i))
    {M N : ℕ} (hMN : 2*N≤M) (hM : M≤n) : Measurable[G (n-N)] (meanStart X n M) := by
  apply Measurable.const_smul (g:=fun w ↦ ∑ j ∈ Finset.range ((M+1)/2),X (n-M+j) w) _ (((((M+1)/2 : ℕ):ℝ))⁻¹)
  apply Finset.measurable_sum; intro j hj
  have h := meanStart_early hMN hM (mem_range.mp hj)
  exact (hX _ (h.le.trans (Nat.sub_le ..))).mono (G.mono h.le) le_rfl

@[expose] noncomputable def pastVector (J : GridRecords G n) (X : ℕ → Ω → Euc d) (N : ℕ) : Ω → Euc d :=
  (J.started N).indicator fun w ↦ ∑ M ∈ Finset.Icc (2*N) n,
    (J.started M).indicator (fun u ↦ (Real.sqrt M)⁻¹ • (X (n-N) u-meanStart X n M u)) w

theorem pastVector_measurable (J : GridRecords G n) (X : ℕ → Ω → Euc d)
    (hX : ∀ i≤n,Measurable[G i] (X i)) (N : ℕ) :
    Measurable[G (n-N)] (J.pastVector X N) := by
  apply Measurable.indicator _ (J.started_measurable N)
  apply Finset.measurable_sum; intro M hM
  obtain ⟨hm,hn⟩ := Finset.mem_Icc.mp hM
  apply Measurable.indicator _ (G.mono (by omega : n-M≤n-N) _ (J.started_measurable M))
  exact ((hX _ (Nat.sub_le ..)).sub (meanStart_measurable X hX hm hn)).const_smul (Real.sqrt M)⁻¹

theorem pastVector_zero_before (J : GridRecords G n) (X : ℕ → Ω → Euc d) {τ : Ω → ℕ}
    (hτ : ∀ s w N,N∈J.grid s w → τ w≤s) (N : ℕ) (w : Ω) (hw : n-N<τ w) :
    J.pastVector X N w=0 := indicator_of_notMem (fun h ↦ hw.not_ge (J.started_after hτ h)) _

theorem meanStart_memLp {P : Measure Ω} (X : ℕ → Ω → Euc d) (hX : ∀ i≤n,MemLp (X i) 2 P)
    {M : ℕ} (hm : M≤n) : MemLp (meanStart X n M) 2 P := by
  apply MemLp.const_smul (f:=fun w ↦ ∑ j ∈ Finset.range ((M+1)/2),X (n-M+j) w) _ (((((M+1)/2 : ℕ):ℝ))⁻¹)
  apply memLp_finsetSum; intro j hj
  have := mem_range.mp hj
  exact hX _ (by omega)

theorem pastVector_memLp {P : Measure Ω} (J : GridRecords G n) (X : ℕ → Ω → Euc d)
    (hX : ∀ i≤n,MemLp (X i) 2 P) (N : ℕ) : MemLp (J.pastVector X N) 2 P := by
  apply MemLp.indicator ((G.le _ _ (J.started_measurable N)).nullMeasurableSet)
  apply memLp_finsetSum; intro M hM
  apply MemLp.indicator ((G.le _ _ (J.started_measurable M)).nullMeasurableSet)
  exact ((hX _ (Nat.sub_le ..)).sub (meanStart_memLp X hX (Finset.mem_Icc.mp hM).2)).const_smul (Real.sqrt M)⁻¹
end GridRecords
end LastIterate.Refinement
