module

public import LastIterate.Cross.Candidates

/-! A row of candidates known at its closing date. Outside the support
of a sampled lag row we clamp the lag from below so no future iterate
is ever inspected; on every valid row the actual dates are unchanged. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory ProbabilityTheory

variable {Ω X Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]

theorem measurable_select_nat {a : Ω → ℕ} (ha : Measurable a) (f : ℕ → Ω → X)
    (hf : ∀ j,Measurable (f j)) : Measurable (fun w ↦ f (a w) w) := by
  intro B hB
  have he : (fun w ↦ f (a w) w) ⁻¹' B = ⋃ j : ℕ,(a ⁻¹' {j}) ∩ (f j ⁻¹' B) := by
    ext w
    constructor
    · intro hw
      exact mem_iUnion.mpr ⟨a w,rfl,hw⟩
    · intro hw
      obtain ⟨j,hj,h⟩ := mem_iUnion.mp hw
      change a w=j at hj
      change f (a w) w∈B
      rwa [hj]
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ (ha (measurableSet_singleton j)).inter (hf j hB)

variable [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E}
    {loss : E → Z → ℝ} {η : ℝ} {P : Measure Ω} {n r : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def sampledPoint (W : ℕ → Ω → H) (n t : ℕ) (K : Ω → Fin r → ℕ)
    (b : Fin r) (w : Ω) : H := W (n-max t (K w b)) w

@[expose] noncomputable def passCandidate (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n s t : ℕ) (K : Ω → Fin r → ℕ) (h : ℝ) (b : Fin r) : Set Ω :=
  {w | excessRisk H μ loss (sampledPoint W n t K b w)/η≤forecastValue o hη W n s w+h/8}

@[expose] noncomputable def filteredRow (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (x₀ : H) (W : ℕ → Ω → H) (n s t : ℕ) (K : Ω → Fin r → ℕ) (h : ℝ) (w : Ω) : Fin r → H :=
  candidateRow x₀ (sampledPoint W n t K) (passCandidate o hη W n s t K h) w

omit [InnerProductSpace ℝ E] [ProperSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem sampledPoint_measurable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (t : ℕ) (K : Ω → Fin r → ℕ) (hK : Measurable[run.filtration (n-t)] K) (b : Fin r) :
    Measurable[run.filtration (n-t)] (sampledPoint W n t K b) :=
  measurable_select_nat (mΩ := run.filtration (n-t)) ((measurable_pi_apply b).comp hK) (fun j ↦ W (n-max t j)) (fun j ↦
    (run.adapted _ (Nat.sub_le ..)).mono (run.filtration.mono (Nat.sub_le_sub_left (le_max_left t j) _)) le_rfl)

theorem filteredRow_measurable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s t : ℕ} (hs : s≤n-t) (K : Ω → Fin r → ℕ) (hK : Measurable[run.filtration (n-t)] K) (h : ℝ) :
    Measurable[run.filtration (n-t)] (filteredRow o hη x₀ W n s t K h) := by
  have hr := (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith (by norm_num)).continuousOn).measurable
  have hV := (run.forecastValue_adapted p o hη (hs.trans (Nat.sub_le ..)) n).mono (run.filtration.mono hs) le_rfl
  refine candidateRow_measurable (mΩ := run.filtration (n-t)) _ _ (sampledPoint_measurable run t K hK) _ (fun b ↦ ?_)
  exact measurableSet_le (((hr.comp (sampledPoint_measurable run t K hK b)).sub_const _).div_const _) (hV.add_const _)

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem filteredRow_exact (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (x₀ : H) (W : ℕ → Ω → H) (n s t : ℕ) (K : Ω → Fin r → ℕ) (h : ℝ) (w : Ω)
    (hvalid : ∀ b,t≤K w b) (hne : ∃ b,excessRisk H μ loss (W (n-K w b) w)/η≤forecastValue o hη W n s w+h/8) :
    range (filteredRow o hη x₀ W n s t K h w) = {y | ∃ b,
      excessRisk H μ loss (W (n-K w b) w)/η≤forecastValue o hη W n s w+h/8 ∧ W (n-K w b) w=y} := by
  simpa only [filteredRow,passCandidate,sampledPoint,max_eq_right (hvalid _),mem_ofPred_eq] using
    candidateRow_range x₀ (sampledPoint W n t K) (passCandidate o hη W n s t K h) w (by
      simpa only [passCandidate,sampledPoint,max_eq_right (hvalid _),mem_ofPred_eq] using hne)

end LastIterate.Cross
