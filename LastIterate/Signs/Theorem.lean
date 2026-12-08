module

public import LastIterate.Signs.Nested

/-! # The manuscript's one-sided bound for nested partial sums -/
public section
namespace LastIterate.Signs

universe u
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

/-- Source dates, with i=0 in Lean denoting the first selected date. -/
@[expose] def GeometricSchedule {r : ℕ} (Q : ℕ) (t : ℝ) (k : Fin r → ℕ) : Prop :=
  ∀ i, t*(Q:ℝ)^i.val ≤ k i ∧ (k i:ℝ) < 2*t*(Q:ℝ)^i.val

/-- Cardinal of the dates at which the true finite score exceeds the
negative extended-real support threshold, written literally as in the paper. -/
@[expose] noncomputable def signDateCount {q r : ℕ} (S : Fin r → RowVector q)
    (v : RowVector q) (b : EReal) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i ↦ -b ≤ (⟪v,S i⟫ : EReal))).card

/-- Finite observation supply. X beyond N has no hypotheses and none of its
values occur in the success count. -/
@[expose] def FiniteSignBound (c C α : ℝ) (Q : ℕ) : Prop :=
  ∀ {q r N : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (RowVector q)} [IsProbabilityMeasure μ] {X : ℕ → Ω → RowVector q}
    (_ : iIndepFun (fun a : Fin N ↦ X a.val) P) (_ : ∀ a : Fin N, HasLaw (X a.val) μ P)
    (_ : Integrable id μ) (_ : (∫ x, x ∂μ)=0) {t : ℝ} (_ : 1 ≤ t) (k : Fin r → ℕ)
    (_ : GeometricSchedule Q t k) (_ : ∀ i, k i ≤ N) (_ : C*((q:ℝ)+1) ≤ r),
      ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ Real.exp (-c*r) ∧
        ∀ ω ∉ B, ∀ v, projectionEssSup μ v < ⊤ →
          α*r ≤ (signDateCount (fun i ↦ prefixValue X (k i) ω) v (projectionEssSup μ v):ℝ)

theorem sign_theorem_finite :
    ∃ c C α : ℝ, ∃ Q : ℕ, 0 < c ∧ 0 < C ∧ 0 < α ∧ 8 ≤ Q ∧ FiniteSignBound.{u} c C α Q := by
  classical
  obtain ⟨c,C,α,L,hc,hC,hα,hL,h⟩ := sign_theorem_grid.{u}
  have hl4 : 8 ≤ L^4 := by nlinarith only [Nat.pow_le_pow_left hL 4]
  refine ⟨c,C,α,L^4,hc,hC,hα,hl4,?_⟩
  intro q r N Ω mΩ P hP μ hμ X hI hl hi hmean t ht k hk hN hr
  let f (n : ℕ) := if h : n < r then k ⟨n,h⟩ else 0
  let d : SignDates L r := {
    t := t, one_le_t := ht, date := Nat.rec 0 (fun n _ ↦ f n), date_zero := rfl
    lower := fun i hi ↦ by simpa [f,hi,pow_mul] using (hk ⟨i,hi⟩).1
    upper := fun i hi ↦ by simpa [f,hi,pow_mul] using (hk ⟨i,hi⟩).2 }
  have hd (i : Fin r) : d.date (i.val+1) = k i := by simp [d,f,i.isLt]
  have hdN : d.date r ≤ N := by
    cases r with
    | zero => exact Nat.zero_le _
    | succ n => exact (hd ⟨n,Nat.lt_succ_self _⟩).le.trans (hN _)
  obtain ⟨B,hm,hp,hgood⟩ := h hI hl hi hmean d hdN hr
  refine ⟨B,hm,hp,fun ω hw v hv ↦ ?_⟩
  obtain ⟨b,hb,_,_,_⟩ := finite_projection_support hi hmean v hv
  have hg := hgood ω hw v hv
  rw [hb,EReal.toReal_coe] at hg
  rw [hb]
  simpa only [SignDates.goodDates, signDateCount, hd, ← EReal.coe_neg,EReal.coe_le_coe_iff] using hg

/-- Original sequential formulation of manuscript `sign:theorem`. There is
one event, valid for every direction (which may be selected after seeing
all the data). The finite-supply theorem supplies the same numerical bounds. -/
theorem sign_theorem :
    ∃ c C α : ℝ, ∃ Q : ℕ, 0 < c ∧ 0 < C ∧ 0 < α ∧ 8 ≤ Q ∧
      ∀ {q r : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {μ : Measure (RowVector q)} [IsProbabilityMeasure μ] {X : ℕ → Ω → RowVector q}
        (_ : iIndepFun X P) (_ : ∀ i, HasLaw (X i) μ P) (_ : Integrable id μ) (_ : (∫ x, x ∂μ)=0)
        {t : ℝ} (_ : 1 ≤ t) (k : Fin r → ℕ) (_ : GeometricSchedule Q t k) (_ : C*((q:ℝ)+1) ≤ r),
        ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ Real.exp (-c*r) ∧
          ∀ ω ∉ B, ∀ v, projectionEssSup μ v < ⊤ →
            α*r ≤ (signDateCount (fun i ↦ prefixValue X (k i) ω) v (projectionEssSup μ v):ℝ) := by
  obtain ⟨c,C,α,Q,hc,hC,hα,hQ,h⟩ := sign_theorem_finite.{u}
  refine ⟨c,C,α,Q,hc,hC,hα,hQ,?_⟩
  intro q r Ω mΩ P hP μ hμ X hI hl hi hmean t ht k hk hr
  let N := ∑ j, k j
  have hn (j : Fin r) : k j ≤ N := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k i)) (Finset.mem_univ _)
  exact h (N := N) (hI.precomp Fin.val_injective) (fun i ↦ hl i.val) hi hmean ht k hk hn hr

end LastIterate.Signs
