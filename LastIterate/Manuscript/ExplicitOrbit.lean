module
public import LastIterate.Levels.OuterData
public import LastIterate.Forecast.Midcut
public import LastIterate.Forecast.Cut

/-! Manuscript-level endpoints with one population objective and trajectory.
The clauses are explicitly quantified together; the constituent proofs
are the very same deterministic and stochastic estimates used downstream. -/
public section
namespace LastIterate.Manuscript
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

/-- Aux. population descent. Both deterministic inequalities hold on the
same canonical orbit from every feasible starting point. The initial
forecast clause specializes that same objective to the initial iterate. -/
theorem aux_population_descent (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (W : ℕ → Ω → H) :
    let F := populationRisk μ loss
    (∀ z∈H, ∀ i : ℕ,
      let y := o.orbit η hη z
      (∀ v∈H, 2*η*(F (y (i+1))-F v) ≤
        ‖y i-v‖^2-‖y (i+1)-v‖^2-‖y (i+1)-y i‖^2) ∧
      ‖y (i+1)-y i‖^2/η≤F (y i)-F (y (i+1))) ∧
    (∀ n : ℕ, 0<n → (∀ x∈H,∀ y∈H,‖x-y‖≤2) → ∀ w : Ω,
      forecastValue o hη W n 0 w≤(2/(η*sqrt n))^2/2) := by
  intro F
  refine ⟨?_, fun n hn hdiam w ↦ forecast_initial_cap o hη W hn hdiam w⟩
  intro z hz i y
  let R := o.orbit_run hη hz (i+1)
  exact ⟨fun v hv ↦ proximal_three_point hη (R.feasible _ le_rfl) hv
    R.convex (R.minimizes i (Nat.lt_succ_self i)),
    R.decrement hη (Nat.lt_succ_self i)⟩

variable [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {n : ℕ} {seed : InitialInformation Ω} {W : ℕ → Ω → H}
    {z : ℕ → Ω → Z} {x₀ : H}

/-- Aux. suffix motion and terminal variation. The single numerical
constant dominates the existing two certified constants. No diameter
assumption is needed for the first clause; the second is the bounded
normalization in the manuscript. The normalization by eta sqrt(j)
is inside the stopped conditional moment and is known at the start. -/
theorem aux_suffix (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hconv : Convex ℝ H)
    (hclosed : IsClosed H) (hη : 0<η) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let V := forecastValue o hη W n
    let C : ℝ := 200000000000000
    (∀ (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w : WithTop ℕ))),
      Measurable[hσ.measurableSpace] K → (∀ w,0<K w) → (∀ w,K w≤(n-σ w)/2) →
      let d := fun w ↦ η*sqrt (K w)
      let X := fun w ↦ o.proxDisplacement (K w*η) (W (n-K w) w)/d w
      let Y := fun w ↦ o.proxDisplacement (K w*η) (W n w)/d w
      let Z := fun w ↦ windowMotion W (n-K w) (K w) w/d w
      ∀ v : ℝ, 2≤v → ∀ᵐ w ∂P, let N := n-σ w
        let B := C*(sqrt v+(2*(K w:ℝ)/N)^lookBeta*midpointSlope o hη N (W (σ w) w))
        (P[fun a ↦ (X a)^v | hσ.measurableSpace] w)^(v⁻¹)≤B ∧
        (P[fun a ↦ (Y a)^v | hσ.measurableSpace] w)^(v⁻¹)≤B ∧
        (P[fun a ↦ (Z a)^v | hσ.measurableSpace] w)^(v⁻¹)≤B) ∧
    (∀ k : ℕ, 0<k → k≤n → (∀ x∈H,∀ y∈H,‖x-y‖≤2) →
      ∀ v : ℝ, 2≤v →
        (∫ w, (max (V n w-V (n-k) w) 0)^v ∂P)^(v⁻¹)≤
          C*(1+log k+v+sqrt v*((k:ℝ)/n)^lookBeta*(2/(η*sqrt n)))) := by
  intro o V C
  refine ⟨?_,?_⟩
  · intro σ K hσ hK hk hhalf d X Y Z v hv
    filter_upwards [run.orbit_midcut p hconv hclosed hη σ K hσ hK hk hhalf v hv] with w hw
    dsimp only at hw ⊢
    have hθ : 0≤midpointSlope o hη (n-σ w) (W (σ w) w) :=
      mul_nonneg (sqrt_nonneg _) Metric.infDist_nonneg
    have hn : 0≤sqrt v+(2*(K w:ℝ)/(n-σ w:ℕ))^lookBeta*midpointSlope o hη (n-σ w) (W (σ w) w) :=
      add_nonneg (sqrt_nonneg _) (mul_nonneg (rpow_nonneg (by positivity) _) hθ)
    have hB := mul_le_mul_of_nonneg_right (show (730000:ℝ)≤C by norm_num [C]) hn
    exact ⟨hw.1.trans hB,hw.2.1.trans hB,hw.2.2.trans hB⟩
  · intro k hk hkn hdiam v hv
    exact run.orbit_cut p hconv hclosed hη hdiam hk hkn v hv

end LastIterate.Manuscript
