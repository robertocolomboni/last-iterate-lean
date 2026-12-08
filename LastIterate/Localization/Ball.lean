module
public import LastIterate.Localization.Coupling

/-! The actual localized admissible experiment, preserving the attained
minimum and controlling the probability of disagreement from the original path. -/
public section
namespace LastIterate.Localization
open Set Metric MeasureTheory ProbabilityTheory
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}
    {loss : E → Z → ℝ} {η G D a : ℝ} {n : ℕ} {x₀ : H} {seed : InitialInformation Ω}

theorem local_ball (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hc : Convex ℝ H) (hk : IsClosed H)
    (hn : 0<n) (hη : 0<η) (hG : 0<G) (ha : 2≤a) (u : H)
    (hmin : IsMinOn (populationRisk μ loss) H u) (hD : ‖(x₀:E)-u‖≤D) :
    let r := 2*D+a*(η*G)*Real.sqrt n
    let K := H ∩ closedBall (x₀:E) r
    IsCompact K ∧ Convex ℝ K ∧ diam K ≤ 2*r ∧ (u:E)∈K ∧
      optimalRisk K μ loss = optimalRisk H μ loss ∧ PopulationLossOn K μ loss G ∧
      ∃ (x' : K) (Y : ℕ → Ω → K), (x':E) = x₀ ∧
        FiniteSampleRun P μ K loss η G n x' seed Y z ∧
        (∀ i ω, ω∈inside K W i → (Y i ω:E)=W i ω) ∧
        P.real (inside K W n)ᶜ ≤ Real.exp (-(9/512)*a^2) := by
  dsimp only
  let r := 2*D+a*(η*G)*Real.sqrt n
  let K := H ∩ closedBall (x₀:E) r
  have hD₀ := (norm_nonneg _).trans hD
  have ha₀ : 0≤a := by linarith
  have hrad : D≤r := by dsimp [r]; linarith only [hD₀,mul_nonneg (mul_nonneg ha₀ (mul_nonneg hη.le hG.le)) (Real.sqrt_nonneg n)]
  have hr := hD₀.trans hrad
  have hstart : (x₀:E)∈K := ⟨x₀.2,mem_closedBall_self hr⟩
  have hu : (u:E)∈K := ⟨u.2,by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev (u:E)] using hD.trans hrad⟩
  have hcK := hc.inter (convex_closedBall (x₀:E) r)
  have hs : K⊆H := inter_subset_left
  obtain ⟨Y,hY,hstay,_,_⟩ := localize_run run p hG.le hη hs (hk.inter isClosed_closedBall) hcK hstart
  refine ⟨(isCompact_closedBall ..).inter_left hk,hcK,diam_le_of_forall_dist_le (by positivity) ?_,hu,?_,
    restrict_population p hs hcK ⟨x₀,hstart⟩,⟨x₀,hstart⟩,Y,rfl,hY,hstay,?_⟩
  · intro v hv w hw
    have hv' : dist v (x₀:E) ≤ r := hv.2
    have hw' : dist w (x₀:E) ≤ r := hw.2
    linarith only [dist_triangle_right v w (x₀:E),hv',hw']
  · rw [optimalRisk_eq_of_min hu (hmin.of_subset hs),optimalRisk_eq_of_min u.2 hmin]
  · apply (measureReal_mono ?_).trans (run.trajectory_excursion_from_start p hn hη hG ha u hmin hD)
    intro ω hbad
    change ∃ j ≤ n, r ≤ ‖(W j ω:E)-x₀‖
    by_contra! h
    apply hbad
    intro j hj
    exact ⟨(W j ω).2,by simpa only [mem_closedBall,dist_eq_norm] using (h j hj).le⟩

end LastIterate.Localization
