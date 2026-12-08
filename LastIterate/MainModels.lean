module
public import LastIterate.Main
/-! The manuscript also singles out model-generated procedures. Supply
the all-comparator one-step event from actual model minimizers, rather than
assuming it in this specialization of the main result. -/
@[expose] public section
namespace LastIterate
open MeasureTheory ProbabilityTheory Set Signs
universe u v
abbrev ModelRates (K : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η G D : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H} (m : ℕ → Ω → RowVector d → ℝ),
    seed.field ≤ mΩ → (∀ i : Fin n, Measurable (z i.val)) →
    iIndepFun (fun i : Fin n ↦ z i.val) P → (∀ i : Fin n, P.map (z i.val)=μ) →
    Indep seed.field (⨆ i : Fin n,mZ.comap (z i.val)) P → (∀ᵐ w ∂P,W 0 w=x₀) →
    (∀ t≤n,Measurable[sampleHistory seed.field (fun i : Fin n ↦ mZ.comap (z i.val)) t] (W t)) →
    (∀ i<n,∀ᵐ w ∂P,ProximalModelStep H η G (W i w) (W (i+1) w) (m i w) (fun y ↦ loss y (z i w))) →
    PopulationLossOn H μ loss G → 0<η → 0<G → Convex ℝ H → IsClosed H →
    (∃ a∈H,IsMinOn (populationRisk μ loss) H a) → Metric.infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D →
    0<d → 0<n →
    ((∫ w,excessRisk H μ loss (W n w) ∂P) ≤ K*(D^2/(n*η)+η*G^2*((d:ℝ)^2/Real.log (Real.exp 1*d)))) ∧
      ∀ δ : ℝ,0<δ → δ<1 → 1-δ≤P.real {w | excessRisk H μ loss (W n w)≤
        K*(D^2/(n*η)+η*G^2*((d:ℝ)^2+((d:ℝ)*Real.sqrt d)*Real.log (Real.exp 1*d/δ)))}
theorem last_iterate_complete :
    ∃ K : ℝ,0<K ∧ InitialExpected.{u,v} K ∧ InitialConfidence.{u,v} K ∧ ModelRates.{u,v} K := by
  obtain ⟨K,hK,he,hp⟩ := last_iterate.{u,v}
  refine ⟨K,hK,he,hp,?_⟩
  intro Ω Z _ _ d n H μ _ loss P _ η G D seed W z x₀ m hs hz hi hμ hi₀ h₀ had hm pl hη hG hH hc hatt hD hd hn
  have run : FiniteSampleRun P μ H loss η G n x₀ seed W z :=
    ⟨hs,hz,hi,hμ,hi₀,h₀,had,modelSteps_ae hη (fun i w ↦ (W i w:RowVector d)) z loss m hm⟩
  exact ⟨he run pl hη hG hH hc hatt hD hd hn,fun δ hδ hδ' ↦ (hp run pl hη hG hH hc hatt hD hd hn δ hδ hδ').2⟩
end LastIterate
