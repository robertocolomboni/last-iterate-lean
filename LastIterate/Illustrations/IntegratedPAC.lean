module
public import LastIterate.Normalization.Bounded
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Introductory bounded-domain mean before the refined dimension gain. -/
public section
namespace LastIterate.Illustrations
open MeasureTheory Set Real Signs
universe u v

theorem confidence_log_integral : (∫ δ in (0:ℝ)..1, log (1/δ))=1 := by
  simp [one_div]

theorem integrated_bounded_pac :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
      {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
      {P : Measure Ω} [IsProbabilityMeasure P] {η G B : ℝ} {seed : InitialInformation Ω}
      {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
      (_ : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (_ : PopulationLossOn H μ loss G)
      (_ : 0<η) (_ : 0<G) (_ : 0<B) (_ : Convex ℝ H) (_ : IsClosed H)
      (_ : ∀ x∈H,∀ y∈H,‖x-y‖≤B) (_ : 0<d) (_ : 0<n),
      ∫ w,excessRisk H μ loss (W n w) ∂P≤C*(B^2/(n*η)+(d:ℝ)^2*η*G^2) := by
  obtain ⟨C,hC,h⟩ := bounded_domain_cross_pac.{u,v}
  refine ⟨C,hC,?_⟩
  intro Ω Z mΩ mZ d n H μ hμ loss P hP η G B seed W samples x₀ run p hη hG hB hH hc hdiam hd hn
  convert (h run p hη hG hB hH hc hdiam hd hn).2 using 1;ring

end LastIterate.Illustrations
