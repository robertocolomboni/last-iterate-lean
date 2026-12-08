module

public import LastIterate.Cross.NumericalConfig
public import LastIterate.Cross.RiskMoment
public import LastIterate.Panel.LocalMain

/-! Convert the calibrated, deterministic scalar data into the stated
normalized confidence rate and its integral. No statistical estimate
is included in a numerical configuration. -/

public section
namespace LastIterate.Cross
open Set Real MeasureTheory Signs Panel
universe u v

theorem risk_with_config {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d n Q : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (hη : 0<η) (hH : Convex ℝ H) (hc : IsClosed H) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    (hd : 0<d) (hn : 0<n) {c₀ C γ L K δ : ℝ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hC : 0≤C) (hγ : γ≤1) (hQ : 0<Q)
    (cfg : NumericalConfig n d Q c₀ C γ (2/(η*sqrt n)) L δ)
    (hbound : 4*L≤K*((2/(η*sqrt n))^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ))) :
    P.real {w | K*((2/(η*sqrt n))^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ))<
      excessRisk H μ loss (W n w)/η}≤δ := by
  have htail := configured_tail run p hη hH hc hdiam hd hn hpanel hC hγ hQ cfg.level cfg.gap cfg.variation
    cfg.order cfg.z_le cfg.z_min cfg.tall cfg.cut cfg.height cfg.rows cfg.cost cfg.size cfg.angle cfg.motion
    cfg.sep cfg.variation_gap cfg.cap cfg.prior
  exact (measureReal_mono (μ := P) (show {w | K*((2/(η*sqrt n))^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ))
    <excessRisk H μ loss (W n w)/η} ⊆ {w | 4*L<excessRisk H μ loss (W n w)/η} from fun _ hw ↦ hbound.trans_lt hw)).trans
      (htail.trans cfg.errors)

/-- Fully quantifier-explicit learner conclusion in the paper's normalized
coordinates. The mean and the tail use a single universal multiplier. -/
@[expose] def NormalizedRiskRate (C : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (_ : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (_ : PopulationLossOn H μ loss 1)
    (_ : 0<η) (_ : Convex ℝ H) (_ : IsClosed H) (_ : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (_ : 0<d) (_ : 0<n),
    let A := 2/(η*sqrt n)
    (∀ δ : ℝ,0<δ → δ<1 → P.real {w | C*(A^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ))
      <excessRisk H μ loss (W n w)/η}≤δ) ∧
      ∫ w,excessRisk H μ loss (W n w)/η ∂P≤C*(A^2+(d:ℝ)^2)

theorem uniform_risk_of_config {c₀ C γ K : ℝ} {Q : ℕ} (hK : 0<K) (hC : 0≤C) (hγ : γ≤1) (hQ : 0<Q)
    (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hcal : ∀ (d n : ℕ),0<d → 0<n → ∀ A δ : ℝ,0<δ → δ<1 →
      ∃ L,4*L≤K*(A^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ)) ∧ Nonempty (NumericalConfig n d Q c₀ C γ A L δ)) :
    NormalizedRiskRate.{u,v} (5*K) := by
  intro Ω Z mΩ mZ d n H μ _ loss P _ η seed W samples x₀ run p hη hH hc hdiam hd hn A
  apply terminal_joint run p hdiam hd hK
  intro δ hδ hδ'
  obtain ⟨L,hbound,⟨cfg⟩⟩ := hcal d n hd hn A δ hδ hδ'
  exact risk_with_config run p hη hH hc hdiam hd hn hpanel hC hγ hQ cfg hbound

end LastIterate.Cross

