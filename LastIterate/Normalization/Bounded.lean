module

public import LastIterate.Normalization.Bounds
public import LastIterate.Cross.PAC

/-! Actual bounded-domain confidence estimate (B-P), and the quadratic
mean following cross:pac. The refined expectation (B-E) is a separate
source theorem and is not asserted here. -/

public section
namespace LastIterate
open MeasureTheory Set Real Signs Normalization Cross
universe u v

theorem bounded_domain_cross_pac :
    ∃ C : ℝ, 0<C ∧
    ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
      {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
      {P : Measure Ω} [IsProbabilityMeasure P] {η G B : ℝ} {seed : InitialInformation Ω}
      {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
      (_ : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (_ : PopulationLossOn H μ loss G)
      (_ : 0<η) (_ : 0<G) (_ : 0<B) (_ : Convex ℝ H) (_ : IsClosed H)
      (_ : ∀ x∈H,∀ y∈H,‖x-y‖≤B) (_ : 0<d) (_ : 0<n),
      (∀ δ : ℝ,0<δ → δ<1 → P.real {w | C*(B^2/(n*η)+η*G^2*((d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ)))<
        excessRisk H μ loss (W n w)}≤δ) ∧
      ∫ w,excessRisk H μ loss (W n w) ∂P≤C*(B^2/(n*η)+η*G^2*(d:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := cross_pac.{u,v}
  exact ⟨C,hC,fun run p hη hG hB hH hc hdiam hd hn ↦ bounded_cross_of_normalized h run p hη hG hB hH hc hdiam hd hn⟩

end LastIterate

