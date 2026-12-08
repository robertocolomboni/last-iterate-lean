module

public import LastIterate.Normalization.Bounds

/-! Apply the same exact unit change to an arbitrary dimension penalty,
in particular d squared / log(e d) for the refined expectation. -/

public section
namespace LastIterate.Normalization
open Set MeasureTheory Real Signs
universe u v

@[expose] def NormalizedMeanRate (R : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (_ : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (_ : PopulationLossOn H μ loss 1)
    (_ : 0<η) (_ : Convex ℝ H) (_ : IsClosed H) (_ : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (_ : 0<d) (_ : 0<n),
    ∫ w,excessRisk H μ loss (W n w)/η ∂P≤C*((2/(η*sqrt n))^2+R d)

theorem mean_to_original {R : ℕ → ℝ} {C : ℝ} (hC : NormalizedMeanRate.{u,v} R C)
    {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η G B : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (p : PopulationLossOn H μ loss G)
    (hη : 0<η) (hG : 0<G) (hB : 0<B) (hH : Convex ℝ H) (hc : IsClosed H)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤B) (hd : 0<d) (hn : 0<n) :
    ∫ w,excessRisk H μ loss (W n w) ∂P ≤ C*(B^2/(n*η)+η*G^2*R d) := by
  obtain ⟨rn,pn,cv,cl,dd,he,hA⟩ := bounded_normalization run p hG hB hH hc hdiam
  have hh := hC rn pn (div_pos (mul_pos hη hG) (half_pos hB)) cv cl dd hd hn
  have he' w : excessRisk (domain H x₀ (B/2)) μ (scaledLoss loss x₀ (B/2) G)
      (pullPoint (x₀:RowVector d) (half_pos hB) (W n w))/(η*G/(B/2))=excessRisk H μ loss (W n w)/(η*G^2) := he w
  change 2/(η*G/(B/2)*sqrt n)=B/(η*G*sqrt n) at hA
  apply raw_mean_conversion P _ hη hG hn
  simpa only [Function.comp_apply,he',hA] using hh

end LastIterate.Normalization

