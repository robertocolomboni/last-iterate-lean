module
public import LastIterate.Refined.EnergyEvent
public import LastIterate.Refinement.IntegratedTail
public import LastIterate.Refinement.LevelRoom
public import LastIterate.Normalization.MeanTransfer
/-! Fixed numerical/stochastic interface for a SINGLE integration level.
The proof of this predicate is separate from the numerical integration. -/
@[expose] public section
namespace LastIterate.Refined
open Set Real MeasureTheory ProbabilityTheory Signs Refinement
universe u v
noncomputable def stochasticRoom (B α : ℝ) : ℝ :=
  max 1 (max (2*(4*(8*(exp 1*4380000)))^2)
    (max (16*(4*(exp 1*4380000))^2) (10*radiusEnergy B/α)))

def ConfiguredRate (_Q : ℕ) (_c _Cpanel C γ U _R B α b M : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (_ : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (_ : PopulationLossOn H μ loss 1)
    (_ : 0<η) (_ : Convex ℝ H) (_ : IsClosed H) (_ : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (_ : 0<d) (_ : 0<n)
    (L : ℝ), LevelRoom d C γ M (2/(η*sqrt n)) L U α b →
    P.real {w | 4*L<excessRisk H μ loss (W n w)/η} ≤
      P.real {w | L≤excessRisk H μ loss (W n w)/η}/16+tailError d (2/(η*sqrt n)) (10^18*(1+B)) b U L

end LastIterate.Refined
