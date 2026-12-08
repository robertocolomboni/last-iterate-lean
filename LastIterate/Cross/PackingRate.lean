module
public import LastIterate.Cross.PackingTail
public import LastIterate.Cross.Numerical
public import LastIterate.Cross.RiskMoment
public import LastIterate.Panel.LocalMain

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence. -/
public section
namespace LastIterate.PackingAlternative
open Set Real MeasureTheory Signs Panel Cross
universe u v
theorem risk_with_config {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d n Q : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (hη : 0<η) (hH : Convex ℝ H) (hc : IsClosed H) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    (hn : 0<n) {c₀ C γ L K δ : ℝ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hC : 0≤C) (hγ : γ≤1) (hQ : 0<Q)
    (cfg : NumericalConfig n (3^d) Q c₀ C γ (2/(η*sqrt n)) L δ)
    (hbound : 4*L≤K*((2/(η*sqrt n))^2+((3^d:ℕ):ℝ)^2+(((3^d:ℕ):ℝ)*sqrt (3^d:ℕ))*log (exp 1*(3^d:ℕ)/δ))) :
    P.real {w | K*((2/(η*sqrt n))^2+((3^d:ℕ):ℝ)^2+(((3^d:ℕ):ℝ)*sqrt (3^d:ℕ))*log (exp 1*(3^d:ℕ)/δ))<
      excessRisk H μ loss (W n w)/η}≤δ := by
  have htail := PackingAlternative.configured_tail run p hη hH hc hdiam hn hpanel hC hγ hQ cfg.level cfg.gap cfg.variation
    cfg.order cfg.z_le cfg.z_min cfg.tall cfg.cut cfg.height cfg.rows cfg.cost cfg.size cfg.angle cfg.motion
    cfg.sep cfg.variation_gap cfg.cap cfg.prior
  exact (measureReal_mono (μ := P) (show {w | K*((2/(η*sqrt n))^2+((3^d:ℕ):ℝ)^2+(((3^d:ℕ):ℝ)*sqrt (3^d:ℕ))*log (exp 1*(3^d:ℕ)/δ))
    <excessRisk H μ loss (W n w)/η} ⊆ {w | 4*L<excessRisk H μ loss (W n w)/η} from fun _ hw ↦ hbound.trans_lt hw)).trans
      (htail.trans cfg.errors)


@[expose] def FixedDimensionRates (C : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (_ : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (_ : PopulationLossOn H μ loss 1)
    (_ : 0<η) (_ : Convex ℝ H) (_ : IsClosed H) (_ : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (_ : 0<n),
    let A := 2/(η*sqrt n)
    (∀ δ : ℝ,0<δ → δ<1 → P.real {w | C*(A^2+((3^d:ℕ):ℝ)^2+(((3^d:ℕ):ℝ)*sqrt (3^d:ℕ))*log (exp 1*(3^d:ℕ)/δ))
      <excessRisk H μ loss (W n w)/η}≤δ) ∧
      ∫ w,excessRisk H μ loss (W n w)/η ∂P≤C*(A^2+((3^d:ℕ):ℝ)^2)


theorem fixed_dimension_rates : ∃ C : ℝ, 0<C ∧ FixedDimensionRates.{u,v} C := by
  obtain ⟨c,C,γ,Q,hc,hC,hγ,hγ',hQ,_,hpanel,_⟩ := panel_local.{u,v} 4380000 (by norm_num)
  have hQ' : 0<Q := by omega
  obtain ⟨K,hK,hcal⟩ := numerical_config hc hC.le hγ hQ'
  refine ⟨5*K,by positivity,?_⟩
  intro Ω Z mΩ mZ d n H μ _ loss P _ η seed W samples x₀ run p hη hH hclosed hdiam hn A
  let b := (3:ℕ)^d
  have hpos : 0<b := by dsimp [b];positivity
  have hprob (δ:ℝ) (hδ:0<δ) (hδ':δ<1) : P.real {w | K*(A^2+(b:ℝ)^2+((b:ℝ)*sqrt b)*log (exp 1*b/δ)) <
      excessRisk H μ loss (W n w)/η} ≤ δ := by
    obtain ⟨L,hbound,⟨cfg⟩⟩ := hcal b n hpos hn A δ hδ hδ'
    exact risk_with_config run p hη hH hclosed hdiam hn hpanel hC.le hγ' hQ' cfg hbound
  refine ⟨?_,mean_of_cross_confidence (terminal_excess_integrable run p hdiam) hK hpos hprob⟩
  intro δ hδ hδ'
  have hlog : 0≤log (exp 1*(b:ℝ)/δ) := by
    apply log_nonneg
    apply (le_div_iff₀ hδ).mpr
    have hex : 1≤exp 1 := by simpa only [exp_zero] using (exp_le_exp.mpr (by norm_num : (0:ℝ)≤1))
    have hb' : (1:ℝ)≤b := Nat.one_le_cast.mpr hpos
    linarith only [one_le_mul_of_one_le_of_one_le hex hb',hδ']
  have hbase : 0≤A^2+(b:ℝ)^2+((b:ℝ)*sqrt b)*log (exp 1*b/δ) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hlog)
  refine (measureReal_mono ?_).trans (hprob δ hδ hδ')
  intro w hw
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hK] : K≤5*K) hbase) hw

end LastIterate.PackingAlternative
