module

public import LastIterate.Manuscript.TailStart

/-! The whole list of prescribed first crossing times is fixed by the
actual forecasts. Aggregate early and steep failures without paying a
factor for the dates or charging the early cutoff once per level. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real Module Cross

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure P] in
theorem FiniteSampleRun.first_forecast_crossing_stopping (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {c : ℕ} (hc : c≤n) (level : ℝ) :
    IsStoppingTime run.filtration (fun w ↦ (firstCross (forecastValue o hη W n) c level w : WithTop ℕ)) :=
  firstCross_stopping _ _ _ (fun _ hs ↦ run.forecastValue_adapted p o hη (hs.trans hc) n) _

theorem FiniteSampleRun.bad_first_crossings [FiniteDimensional ℝ E]
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (hconv : Convex ℝ H) (hclosed : IsClosed H) (hη : 0<η) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    {c m : ℕ} (hc : c<n) (level : Fin m → ℝ) {L z : ℝ} (hlevel : ∀ i,2*L≤level i)
    (hL : 10^15*(1+(2/(η*sqrt n))^2)≤L) (hz : 10^12*(1+sqrt (finrank ℝ E))≤z) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let V := forecastValue o hη W n
    let N₀ := outerCutoff n (2/(η*sqrt n))
    let τ := fun i ↦ firstCross V c (level i)
    P.real {w | ∃ i, τ i w≤c ∧ (τ i w≤n-N₀ ∨ z<midpointSlope o hη (n-τ i w) (W (τ i w) w))} ≤
      exp (-L/10^12)+m*(4*exp (-(z^2/10^13))) := by
  intro o V N₀ τ
  have hvisits := run.bad_level_visits p hconv hclosed hη hdiam (by omega : 0<n) level hL hz
  have hv₀ w (i : Fin m) : V 0 w<level i := by
    have hv := forecast_initial_cap o hη W (by omega : 0<n) hdiam w
    change V 0 w≤_ at hv
    nlinarith only [hv,hL,hlevel i,sq_nonneg (2/(η*sqrt n))]
  have hsub : {w | ∃ i, τ i w≤c ∧ (τ i w≤n-N₀ ∨ z<midpointSlope o hη (n-τ i w) (W (τ i w) w))} ≤ᵐ[P]
      {w | (∃ s≤n-N₀,2*L≤V s w) ∨
        ∃ i : Fin m,∃ s<n,n-s≤N₀ ∧ V s w∈Icc (level i) (level i+2) ∧
          z≤midpointSlope o hη (n-s) (W s w)} := by
    filter_upwards [run.forecast_jump p o hη] with w hj
    rintro ⟨i,ht,hh⟩
    have hv := firstCross_visit (hv₀ w i) (fun s (hs : s<c) ↦ hj s (hs.trans hc)) ht
    by_cases hx : τ i w≤n-N₀
    · exact Or.inl ⟨τ i w,hx,(hlevel i).trans hv.1⟩
    · exact Or.inr ⟨i,τ i w,ht.trans_lt hc,by omega,hv,(hh.resolve_left hx).le⟩
  have hh := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
  exact hh.trans hvisits

end LastIterate
