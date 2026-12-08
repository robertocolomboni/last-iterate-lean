module

public import LastIterate.Normalization.Run
public import LastIterate.Normalization.Risk
public import LastIterate.Cross.ChoiceToRisk

/-! Bounded-domain tail in original units (B-P); the coarse quadratic
mean from the crossing result (not the refined B-E). The independent
mean conversion also admits the later logarithmically improved penalty. -/

public section
namespace LastIterate.Normalization
open Set MeasureTheory Real Signs Cross
universe u v

theorem bounded_normalization {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {H : Set E} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {P : Measure Ω}
    {η G B : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (p : PopulationLossOn H μ loss G)
    (hG : 0<G) (hB : 0<B) (hH : Convex ℝ H) (hc : IsClosed H) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤B) :
    let r := B/2
    let hr := half_pos hB
    let K := domain H x₀ r
    let b := scaledLoss loss x₀ r G
    let Y (i : ℕ) := pullPoint (x₀:E) hr ∘ W i
    FiniteSampleRun P μ K b (η*G/r) 1 n (pullPoint (x₀:E) hr x₀) seed Y samples ∧
      PopulationLossOn K μ b 1 ∧ Convex ℝ K ∧ IsClosed K ∧ (∀ x∈K,∀ y∈K,‖x-y‖≤2) ∧
      (∀ w,excessRisk K μ b (Y n w)/(η*G/r)=excessRisk H μ loss (W n w)/(η*G^2)) ∧
      2/((η*G/r)*sqrt n)=B/(η*G*sqrt n) := by
  intro r hr K b Y
  have hb : Bornology.IsBounded H := Metric.isBounded_iff.mpr ⟨B,by
    intro x hx y hy;simpa only [dist_eq_norm] using hdiam _ hx _ hy⟩
  exact ⟨scaled_run run hr hG,normalized_population p x₀ hr hG hH,normalized_convex _ _ hH,normalized_closed _ _ hc,
    normalized_diameter _ hr (fun x hx y hy ↦ (hdiam x hx y hy).trans_eq (by dsimp only [r];ring)),
    fun w ↦ terminal_units p x₀ hr hG hc hb (W n w),tracking_units B η G n hB⟩

theorem raw_bound_identity {η G : ℝ} (hη : 0<η) (hG : 0<G) (B R C : ℝ) {n : ℕ} (hn : 0<n) :
    (C*((B/(η*G*sqrt n))^2+R))*(η*G^2)=C*(B^2/(n*η)+η*G^2*R) := by
  have hr : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hs := sqrt_pos.mpr hr
  field_simp [hη.ne',hG.ne',hs.ne',hr.ne',sq_sqrt hr.le]
  ring_nf
  rw [sq_sqrt hr.le]

theorem raw_tail_conversion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    {η G B R C δ : ℝ} {n : ℕ} (hη : 0<η) (hG : 0<G) (hn : 0<n)
    (h : P.real {w | C*((B/(η*G*sqrt n))^2+R)<X w/(η*G^2)}≤δ) :
    P.real {w | C*(B^2/(n*η)+η*G^2*R)<X w}≤δ := by
  simpa only [lt_div_iff₀ (mul_pos hη (sq_pos_of_pos hG)),raw_bound_identity hη hG B R C hn] using h

theorem raw_mean_conversion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    {η G B R C : ℝ} {n : ℕ} (hη : 0<η) (hG : 0<G) (hn : 0<n)
    (h : ∫ w,X w/(η*G^2) ∂P≤C*((B/(η*G*sqrt n))^2+R)) :
    ∫ w,X w ∂P≤C*(B^2/(n*η)+η*G^2*R) := by
  rw [integral_div,div_le_iff₀ (mul_pos hη (sq_pos_of_pos hG)),raw_bound_identity hη hG B R C hn] at h
  exact h

/-- Loss units are not simply set to one: the original learner is transported with starting-point
centering, its raw integral and infimum are transported, then the explicit factors are restored. -/
theorem bounded_cross_of_normalized {C : ℝ} (hC : NormalizedRiskRate.{u,v} C)
    {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η G B : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (p : PopulationLossOn H μ loss G)
    (hη : 0<η) (hG : 0<G) (hB : 0<B) (hH : Convex ℝ H) (hc : IsClosed H)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤B) (hd : 0<d) (hn : 0<n) :
    (∀ δ : ℝ,0<δ → δ<1 → P.real {w | C*(B^2/(n*η)+η*G^2*((d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ)))<
      excessRisk H μ loss (W n w)}≤δ) ∧
    ∫ w,excessRisk H μ loss (W n w) ∂P≤C*(B^2/(n*η)+η*G^2*(d:ℝ)^2) := by
  let r := B/2
  have hr : 0<r := half_pos hB
  obtain ⟨rn,pn,cv,cl,hdia,he,hA⟩ := bounded_normalization run p hG hB hH hc hdiam
  have hh := hC rn pn (div_pos (mul_pos hη hG) hr) cv cl hdia hd hn
  obtain ⟨ht,hm⟩ := hh
  have he' w : excessRisk (domain H x₀ (B/2)) μ (scaledLoss loss x₀ (B/2) G)
      (pullPoint (x₀:RowVector d) (half_pos hB) (W n w))/(η*G/(B/2))=excessRisk H μ loss (W n w)/(η*G^2) := he w
  change 2/(η*G/(B/2)*sqrt n)=B/(η*G*sqrt n) at hA
  constructor
  · intro δ hδ hδ'
    apply raw_tail_conversion P _ hη hG hn
    have hp := ht δ hδ hδ'
    simp only [Function.comp_apply,he',hA] at hp
    rwa [← add_assoc]
  · apply raw_mean_conversion P _ hη hG hn
    simpa only [Function.comp_apply,he',hA] using hm

end LastIterate.Normalization

