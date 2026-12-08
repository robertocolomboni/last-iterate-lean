module
public import LastIterate.Cross.Numerical
public import LastIterate.Cross.BadStarts
public import LastIterate.Signs.RowPatterns

/-! One actual calibrated family of levels; each bound is evaluated
at its own shared L, z, cutoff and confidence, not at independent
choices of constants. -/
public section
namespace LastIterate.Manuscript
open Set Filter MeasureTheory ProbabilityTheory Real Module Cross Signs
universe u v
variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    {d n Q : ℕ} {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : RowVector d → Z → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

/-- Aux. exceptional starting time indices. In addition to witnessing
that the numerical configurations exist, the theorem proves the
assertion for EVERY such configuration. In particular it applies to
the actual configuration chosen by the tail assembly. The all-visit
bound uses >= z and also allows any early visit to 2L (stronger than
the strict-slope/first-crossing event in the paper). -/
theorem aux_tail_start (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hconv : Convex ℝ H) (hclosed : IsClosed H)
    (hη : 0<η) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (hd : 0<d) (hn : 0<n)
    {c₀ C γ δ : ℝ} (hc₀ : 0<c₀) (hC : 0≤C) (hγ : 0<γ) (hQ : 0<Q)
    (hδ : 0<δ) (hδ' : δ<1) :
    let A := 2/(η*sqrt n)
    (∃ L : ℝ, Nonempty (NumericalConfig n d Q c₀ C γ A L δ)) ∧
    (∀ L : ℝ, ∀ cfg : NumericalConfig n d Q c₀ C γ A L δ,
      let o := p.proxObjective (by norm_num) hconv hclosed
      let V := forecastValue o hη W n
      let N₀ := outerCutoff n A
      let close := n-cutoff n Q (cfg.r+1) L
      let m := 6*d
      let level (i : Fin m) := 2*L+(i.val+1:ℝ)*cfg.h
      let τ := fun i ↦ firstCross V close (level i)
      let late := fun w ↦ ∃ i : Fin m,∃ s<n,n-s≤N₀ ∧
        V s w∈Icc (level i) (level i+2) ∧ cfg.z≤midpointSlope o hη (n-s) (W s w)
      let bound := exp (-L/10^12)+m*(4*exp (-(cfg.z^2/10^13)))
      P.real {w | (∃ s≤n-N₀,2*L≤V s w) ∨ late w}≤bound ∧
      P.real {w | (∃ i,τ i w≤close ∧ τ i w≤n-N₀) ∨ late w}≤bound ∧
      P.real {w | ∃ i,τ i w≤close ∧ (τ i w≤n-N₀ ∨
        cfg.z<midpointSlope o hη (n-τ i w) (W (τ i w) w))}≤bound ∧
      bound≤δ/4) := by
  intro A
  obtain ⟨K,_,hcal⟩ := numerical_config hc₀ hC hγ hQ
  obtain ⟨L,_,hL⟩ := hcal d n hd hn A δ hδ hδ'
  refine ⟨⟨L,hL⟩,?_⟩
  intro L cfg o V N₀ close m level τ late bound
  have hz : 10^12*(1+sqrt (finrank ℝ (RowVector d)))≤cfg.z := by simpa using cfg.z_min
  have hvisit : P.real {w | (∃ s≤n-N₀,2*L≤V s w) ∨ late w}≤bound :=
    run.bad_level_visits p hconv hclosed hη hdiam hn level cfg.tall hz
  have hlev (i : Fin m) : 2*L≤level i :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) cfg.gap.le)
  have hsub : {w | (∃ i,τ i w≤close ∧ τ i w≤n-N₀) ∨ late w} ⊆
      {w | (∃ s≤n-N₀,2*L≤V s w) ∨ late w} := by
    intro w hw
    rcases hw with ⟨i,hi,he⟩|hl
    · have hv : level i≤V (τ i w) w :=
        ((firstCross_spec V close (level i) w).resolve_left
          (fun h ↦ by change τ i w=close+1 at h;omega)).2
      exact Or.inl ⟨τ i w,he,(hlev i).trans hv⟩
    · exact Or.inr hl
  have hc : close<n := by
    obtain ⟨hk,_,_⟩ := cutoff_bounds (Q:=Q) (r:=cfg.r+1) hn hQ (by linarith [cfg.level] : 0≤L)
    dsimp only [close];omega
  exact ⟨hvisit,(measureReal_mono hsub).trans hvisit,
    run.bad_first_crossings p hconv hclosed hη hdiam hc level hlev cfg.tall hz,
    cfg.split_errors.2.1⟩

end LastIterate.Manuscript
