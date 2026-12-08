module

public import LastIterate.Cross.StageBank
public import LastIterate.Cross.StageDates
public import LastIterate.Cross.FilteredRow
public import LastIterate.Cross.ProtocolLists

/-! The actual comparison records used by the level recursion. In a
later stage the old retained row is known at its closing date, and the
new proximal forecast is known at its anchor date. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory ProbabilityTheory Panel.Commit

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {H : Set E} {η : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {n m r : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

@[expose] def stageOf (i : BankIndex m n) := i.1.val

@[expose] def stageK (m n r j t : ℕ) (w : Ω × Bank m n r) : Fin r → ℕ :=
  if h : j<m ∧ 0<t ∧ t≤n then bankRow ((⟨j,h.1⟩,⟨t-1,by omega⟩) : BankIndex m n) w else fun _ ↦ 0

@[expose] noncomputable def stageRecord (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (x₀ : H) (W : ℕ → Ω → H) (m n Q r j s : ℕ) (L h : ℝ) (w : Ω × Bank m n r) (b : Fin r) : E :=
  (filteredRow o hη x₀ (fun a ↦ W a ∘ Prod.fst) n s (stageT n Q r L s)
    (stageK m n r j (stageT n Q r L s)) h w b : H)

@[expose] noncomputable def stageCenter (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (m n r : ℕ) (L : ℝ) (_ s : ℕ) (w : Ω × Bank m n r) : E :=
  o.feasibleOrbit hη (stageJ n L s) (W (stageAnchor n L s) w.1)

variable (ν : BankIndex m n → Measure (Fin r → ℕ)) [∀ i,IsProbabilityMeasure (ν i)]

omit [InnerProductSpace ℝ E] [ProperSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem stageK_past (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) {j i : ℕ} (hj : j < i) (s t : ℕ) :
    Measurable[(pastRun ν run stageOf i).filtration s] (stageK m n r j t) := by
  unfold stageK
  split_ifs with h
  · exact pastRun_reads ν run stageOf (i := (⟨j,h.1⟩,⟨t-1,by omega⟩)) hj s
  · exact measurable_const

theorem stageRecord_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (Q : ℕ) (L h : ℝ) {j i s : ℕ} (hj : j < i) (hs : s≤stageClose n Q r L s) :
    Measurable[(pastRun ν run stageOf i).filtration (stageClose n Q r L s)] (stageRecord o hη x₀ W m n Q r j s L h) := by
  have hM := filteredRow_measurable (pastRun ν run stageOf i) p o hη (t := stageT n Q r L s) hs _
    (stageK_past ν run hj (stageClose n Q r L s) (stageT n Q r L s)) h
  let : MeasurableSpace (Ω × Bank m n r) := (pastRun ν run stageOf i).filtration (stageClose n Q r L s)
  exact measurable_pi_iff.mpr (fun b ↦ measurable_subtype_coe.comp ((measurable_pi_apply b).comp hM))

omit [IsProbabilityMeasure μ] in
theorem stageCenter_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (L : ℝ) (i j s : ℕ) :
    Measurable[(pastRun ν run stageOf i).filtration (stageAnchor n L s)] (stageCenter o hη W m n r L j s) :=
  measurable_subtype_coe.comp ((o.feasibleOrbit_measurable hη _).comp
    ((pastRun ν run stageOf i).adapted (stageAnchor n L s) (Nat.sub_le ..)))

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem stageRecord_mem (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (x₀ : H)
    (W : ℕ → Ω → H) (m n Q r j s : ℕ) (L h : ℝ) (w : Ω × Bank m n r) (b : Fin r) :
    stageRecord o hη x₀ W m n Q r j s L h w b∈H :=
  (filteredRow o hη x₀ (fun a ↦ W a ∘ Prod.fst) n s (stageT n Q r L s) _ h w b).2

end LastIterate.Cross

