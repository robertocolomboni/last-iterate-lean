module

public import LastIterate.Signs.Theorem

/-! # Reversing a fresh finite supply gives the suffix assertion -/
public section
namespace LastIterate.Signs

universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Actual sum of the last k observations in the original ordering. -/
@[expose] noncomputable def suffixValue {Ω E : Type*} [AddCommMonoid E] {N : ℕ}
    (X : Fin N → Ω → E) (k : ℕ) (ω : Ω) : E :=
  ∑ i : Fin N with N-k ≤ i.val, X i ω

private def reverseSupply {Ω E : Type*} [Zero E] {N : ℕ} (X : Fin N → Ω → E) (a : ℕ) (ω : Ω) : E :=
  if h : a<N then X (Fin.rev ⟨a,h⟩) ω else 0

private theorem prefix_reversed_eq_suffix {Ω E : Type*} [AddCommMonoid E] {N k : ℕ}
    (X : Fin N → Ω → E) (hk : k ≤ N) (ω : Ω) :
    prefixValue (reverseSupply X) k ω = suffixValue X k ω := by
  classical
  let f (j : ℕ) := reverseSupply X j ω
  have he : (∑ j ∈ Finset.range k, f j) = ∑ i : Fin N, if i.val < k then f i.val else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then f i else 0), ← Finset.sum_filter]
    have hr : (Finset.range N).filter (· < k) = Finset.range k := by ext j; simp; omega
    rw [hr]
  calc
    _ = _ := he
    _ = ∑ i : Fin N, (if N-k ≤ i.rev.val then X i.rev ω else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      have hre : N-k ≤ i.rev.val ↔ i.val < k := by simp [Fin.rev]; omega
      simp only [hre,f,reverseSupply,dite_eq_left i.isLt]
    _ = suffixValue X k ω := by
      rw [suffixValue,Finset.sum_filter]
      exact Equiv.sum_comp (@Fin.revPerm N) (fun i : Fin N ↦ if N-k ≤ i.val then X i ω else 0)

/-- Suffix version with exactly the constants from the same finite prefix
theorem. In particular the proof needs no infinite extension of a fresh
finite supply. -/
theorem FiniteSignBound.suffix {c C α : ℝ} {Q : ℕ} (h : FiniteSignBound.{u} c C α Q)
    {q r N : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (RowVector q)} [IsProbabilityMeasure μ] {X : Fin N → Ω → RowVector q}
    (hI : iIndepFun X P) (hl : ∀ i, HasLaw (X i) μ P) (hi : Integrable id μ) (hm : (∫ x, x ∂μ)=0)
    {t : ℝ} (ht : 1 ≤ t) (k : Fin r → ℕ) (hk : GeometricSchedule Q t k) (hN : ∀ i, k i ≤ N)
    (hr : C*((q:ℝ)+1) ≤ r) :
    ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ Real.exp (-c*r) ∧
      ∀ ω ∉ B, ∀ v, projectionEssSup μ v < ⊤ →
        α*r ≤ (signDateCount (fun i ↦ suffixValue X (k i) ω) v (projectionEssSup μ v):ℝ) := by
  have he (i : Fin N) : reverseSupply X i.val = X i.rev := by funext ω; simp [reverseSupply,i.isLt]
  have hR : iIndepFun (fun a : Fin N ↦ reverseSupply X a.val) P := by
    simp_rw [he]
    exact hI.precomp (Fin.revPerm (n := N)).injective
  have hs := h hR (fun i ↦ (he i).symm ▸ hl i.rev) hi hm ht k hk hN hr
  simpa only [prefix_reversed_eq_suffix X (hN _) _] using hs

end LastIterate.Signs
