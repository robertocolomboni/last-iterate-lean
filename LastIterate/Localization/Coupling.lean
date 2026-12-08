module
public import LastIterate.Localization.Updates

/-! The original and localized experiments are on exactly the same space,
with identical observations, seed and starting point. -/
public section
namespace LastIterate.Localization
open Set MeasureTheory ProbabilityTheory
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {μ : Measure Z}
    {H K : Set E} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {loss : E → Z → ℝ}
    {η G : ℝ} {n : ℕ} {x₀ : H} {seed : InitialInformation Ω}

@[expose] def inside (K : Set E) (W : ℕ → Ω → H) (i : ℕ) : Set Ω :=
  {ω | ∀ j ≤ i, (W j ω:E)∈K}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem inside_measurable (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (hk : IsClosed K) (i : ℕ) (hi : i≤n) : MeasurableSet[run.filtration i] (inside K W i) := by
  have he : inside K W i = ⋂ j : ℕ, ⋂ _ : j ≤ i, (fun ω ↦ (W j ω:E)) ⁻¹' K := by ext ω; simp [inside]
  rw [he]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦
    ((measurable_subtype_coe.comp (run.adapted j (hj.trans hi))).mono (run.filtration.mono hj) le_rfl) hk.measurableSet

noncomputable def coupled (K : Set E) (W : ℕ → Ω → H) (z : ℕ → Ω → Z)
    (π : E → K) (T : K × Z → K) : ℕ → Ω → K := by
  classical
  exact fun i ↦ Nat.rec (fun ω ↦ π (W 0 ω)) (fun j old ω ↦
    if ω∈inside K W j then π (W (j+1) ω) else T (old ω,z j ω)) i

omit mΩ mZ [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coupled_inside (π : E → K) (hπ : ∀ y∈K, (π y:E)=y) (T : K × Z → K)
    (i : ℕ) (ω : Ω) (h : ω∈inside K W i) : (coupled K W z π T i ω:E) = W i ω := by
  cases i with
  | zero => exact hπ _ (h 0 le_rfl)
  | succ j =>
    have hp : ω∈inside K W j := fun a ha ↦ h _ (ha.trans (Nat.le_succ j))
    simpa [coupled,hp] using hπ (W (j+1) ω) (h (j+1) le_rfl)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem coupled_adapted (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (hk : IsClosed K) (π : E → K) (hπ : Measurable π) (T : K × Z → K) (hT : Measurable T) :
    ∀ i≤n, Measurable[run.filtration i] (coupled K W z π T i) := by
  classical
  intro i; induction i with
  | zero => intro hi; exact hπ.comp (measurable_subtype_coe.comp (run.adapted 0 hi))
  | succ i ih =>
    intro hi
    have hm := run.filtration.mono (Nat.le_succ i)
    exact Measurable.ite (hm _ (inside_measurable run hk i (by omega)))
      (hπ.comp (measurable_subtype_coe.comp (run.adapted _ hi)))
      (hT.comp (((ih (by omega)).mono hm le_rfl).prodMk (run.sample_measurable_succ ⟨i,by omega⟩)))

/-- Localize any adapted one-step learner. The last two clauses identify
the actual projection on the first proposed exit and exact proximal
optimality on all later rounds, not just the equality off the exit event. -/
theorem localize_run [IsProbabilityMeasure μ] (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hG : 0≤G) (hη : 0<η)
    (hs : K⊆H) (hk : IsClosed K) (hc : Convex ℝ K) (hstart : (x₀:E)∈K) :
    ∃ Y : ℕ → Ω → K, FiniteSampleRun P μ K loss η G n ⟨x₀,hstart⟩ seed Y z ∧
      (∀ i ω, ω∈inside K W i → (Y i ω:E)=W i ω) ∧
      (∀ i ω, ω∈inside K W i → Y (i+1) ω = project hk hc ⟨x₀,hstart⟩ (W (i+1) ω)) ∧
      (∀ i ω, ω∉inside K W i → IsExactProx K (fun x ↦ loss x (z i ω)) η (Y i ω) (Y (i+1) ω)) := by
  classical
  let hn : K.Nonempty := ⟨x₀,hstart⟩
  let π := project hk hc hn
  obtain ⟨T,hT,hm⟩ := sample_prox (restrict_population p hs hc hn) hk hc hn hη hG
  let Y := coupled K W z π T
  have hstay := coupled_inside (W:=W) (z:=z) π (fun _ h ↦ project_fixed hk hc hn h) T
  have hproj (i : ℕ) (ω : Ω) (h : ω∈inside K W i) : Y (i+1) ω = π (W (i+1) ω) := by simp [Y,coupled,h]
  have hprox (i : ℕ) (ω : Ω) (h : ω∉inside K W i) : Y (i+1) ω = T (Y i ω,z i ω) := by simp [Y,coupled,h]
  refine ⟨Y,⟨run.seed_le,run.observed,run.iid_independent,run.law,run.seed_independent,?_,
    coupled_adapted run hk π (project_continuous hk hc hn).measurable T hT,?_⟩,hstay,hproj,?_⟩
  · filter_upwards [run.initial] with ω h; apply Subtype.ext
    change (π (W 0 ω):E) = x₀
    rw [h]; exact project_fixed hk hc hn hstart
  · filter_upwards [run.steps] with ω hsteps
    intro i hi u hu
    change 2*η*(loss (Y i ω) (z i ω)-loss u (z i ω)) ≤
      ‖(Y i ω:E)-u‖^2 - ‖(Y (i+1) ω:E)-u‖^2 + η^2*G^2
    by_cases h : ω∈inside K W i
    · rw [hproj i ω h,show (Y i ω:E)=(W i ω:E) from hstay i ω h]
      have hstep := hsteps i hi u (hs hu)
      change 2*η*(loss (W i ω) (z i ω)-loss u (z i ω)) ≤
        ‖(W i ω:E)-u‖^2 - ‖(W (i+1) ω:E)-u‖^2 + η^2*G^2 at hstep
      have hred := project_reduces hk hc hn (W (i+1) ω) hu
      change ‖(π (W (i+1) ω):E)-u‖^2 + _ ≤ _ at hred
      linarith only [hstep,hred,sq_nonneg ‖(π (W (i+1) ω):E)-(W (i+1) ω:E)‖]
    · rw [hprox i ω h]; exact one_step hη (hm (Y i ω,z i ω)) hu
  · intro i ω h; rw [hprox i ω h]; exact ⟨(hm _).next_mem,(hm _).minimizes⟩

end LastIterate.Localization
