module

public import LastIterate.Signs.RandomDates

/-! # All three conclusions of the boxed `sign:theorem`, with common constants -/
public section
namespace LastIterate.Signs

universe u
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-- Transfer the finite product-space bound to any original probability
space, without choosing its numerical constants again. -/
theorem FiniteSignBound.on_any_space {c C α : ℝ} {Q : ℕ} (h : FiniteSignBound.{0} c C α Q) :
    FiniteSignBound.{u} c C α Q := by
  classical
  intro q r N Ω mΩ P hP μ hμ X hI hl hi hm t ht k hk hN hr
  let Z (ω : Ω) (i : Fin N) := X i.val ω
  let ν := Measure.pi (fun _ : Fin N ↦ μ)
  have hZ : HasLaw Z ν P := hI.hasLaw_pi hl
  let U (i : ℕ) (z : Fin N → RowVector q) := if hi : i<N then z ⟨i,hi⟩ else 0
  have he (i : Fin N) : U i.val = Function.eval i := by funext x; simp [U,i.isLt,Function.eval]
  have hu (i : Fin N) : HasLaw (U i.val) μ ν := by rw [he]; exact (measurePreserving_eval (fun _ : Fin N ↦ μ) i).hasLaw
  have hUI : iIndepFun (fun i : Fin N ↦ U i.val) ν := by
    simp_rw [he]
    exact iIndepFun_pi (X := fun _ ↦ id) (μ := fun _ : Fin N ↦ μ) (fun _ ↦ aemeasurable_id)
  obtain ⟨A,hAm,hAp,hgood⟩ := h hUI hu hi hm ht k hk hN hr
  obtain ⟨B,hB,hBm,hEq⟩ := (hZ.aemeasurable.nullMeasurable hAm).exists_measurable_superset_ae_eq
  refine ⟨B,hBm,(measureReal_congr hEq).le.trans ((hZ.measureReal_eq (p := (· ∈ A)) hAm).le.trans hAp),?_⟩
  intro ω hw v hv
  have hg := hgood (Z ω) (fun hh ↦ hw (hB hh)) v hv
  have hsum (i : Fin r) : prefixValue U (k i) (Z ω) = prefixValue X (k i) ω := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjN := (Finset.mem_range.mp hj).trans_le (hN i)
    simp [U,Z,hjN]
  simpa only [hsum] using hg

/-- The three forms in the boxed source theorem. Its fields are the full
claims on the original samples, not auxiliary proof obligations. -/
structure OneSidedSignConclusions (c C α : ℝ) (Q : ℕ) : Prop where
  /-- Fixed geometric dates and the actual nested partial sums. -/
  fixedDates : ∀ {q r : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (RowVector q)} [IsProbabilityMeasure μ] {X : ℕ → Ω → RowVector q}
    (_ : iIndepFun X P) (_ : ∀ i, HasLaw (X i) μ P)
    (_ : Integrable id μ) (_ : (∫ x, x ∂μ)=0) {t : ℝ} (_ : 1 ≤ t)
    (k : Fin r → ℕ) (_ : GeometricSchedule Q t k) (_ : C*((q:ℝ)+1) ≤ r),
      ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ Real.exp (-c*r) ∧
        ∀ ω ∉ B, ∀ v, projectionEssSup μ v < ⊤ →
          α*r ≤ (signDateCount (fun i ↦ prefixValue X (k i) ω) v (projectionEssSup μ v):ℝ)
  /-- Independently sampled dates, conditionally on their sigma-field. -/
  conditionalDates : ∀ {q r : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (RowVector q)} [IsProbabilityMeasure μ] {X : ℕ → Ω → RowVector q}
    (_ : iIndepFun X P) (_ : ∀ i, HasLaw (X i) μ P)
    (_ : Integrable id μ) (_ : (∫ x, x ∂μ)=0) {t : ℝ} (_ : 1 ≤ t)
    (K : Ω → Fin r → ℕ) (_ : Measurable K) (_ : IndepFun K (fun ω i ↦ X i ω) P)
    (_ : ∀ᵐ ω ∂P, GeometricSchedule Q t (K ω)) (_ : C*((q:ℝ)+1) ≤ r),
      ∃ B : Set Ω, MeasurableSet B ∧
        (∀ᵐ ω ∂P, P[B.indicator (fun _ ↦ (1:ℝ)) | MeasurableSpace.comap K inferInstance] ω ≤ Real.exp (-c*r)) ∧
        ∀ ω ∉ B, ∀ v, projectionEssSup μ v < ⊤ →
          α*r ≤ (signDateCount (fun i ↦ prefixValue X (K ω i) ω) v (projectionEssSup μ v):ℝ)
  /-- A fresh finite family, with true terminal intervals in original order. -/
  reversedSuffixes : ∀ {q r N : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (RowVector q)} [IsProbabilityMeasure μ] {X : Fin N → Ω → RowVector q}
    (_ : iIndepFun X P) (_ : ∀ i, HasLaw (X i) μ P)
    (_ : Integrable id μ) (_ : (∫ x, x ∂μ)=0) {t : ℝ} (_ : 1 ≤ t)
    (k : Fin r → ℕ) (_ : GeometricSchedule Q t k) (_ : ∀ i, k i ≤ N) (_ : C*((q:ℝ)+1) ≤ r),
      ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ Real.exp (-c*r) ∧
        ∀ ω ∉ B, ∀ v, projectionEssSup μ v < ⊤ →
          α*r ≤ (signDateCount (fun i ↦ suffixValue X (k i) ω) v (projectionEssSup μ v):ℝ)

/-- Entire boxed `sign:theorem` with ONE numerical choice for the ordinary
prefix, conditional random-date, and reversed fresh finite-sample forms. -/
theorem sign_theorem_complete :
    ∃ c C α : ℝ, ∃ Q : ℕ, 0<c ∧ 0<C ∧ 0<α ∧ 8≤Q ∧ OneSidedSignConclusions.{u} c C α Q := by
  obtain ⟨c,C,α,Q,hc,hC,hα,hQ,h⟩ := sign_theorem_finite.{0}
  have hf : FiniteSignBound.{u} c C α Q := h.on_any_space
  refine ⟨c,C,α,Q,hc,hC,hα,hQ,⟨?_,?_,?_⟩⟩
  · intro q r Ω mΩ P hP μ hμ X hI hl hi hm t ht k hk hr
    let N := ∑ i, k i
    have hN (j : Fin r) : k j ≤ N := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k i)) (Finset.mem_univ _)
    exact hf (N := N) (hI.precomp Fin.val_injective) (fun i ↦ hl _) hi hm ht k hk hN hr
  · intro q r Ω mΩ P hP μ hμ X hI hl hi hm t ht K hK hind hvalid hr
    exact h.independent_dates_sequence (by omega) hI hl hi hm ht K hK hind hvalid hr
  · intro q r N Ω mΩ P hP μ hμ X hI hl hi hm t ht k hk hN hr
    exact hf.suffix hI hl hi hm ht k hk hN hr

end LastIterate.Signs
