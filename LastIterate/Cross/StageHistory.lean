module

public import LastIterate.Cross.StageRecords
public import LastIterate.Cross.BadStarts

/-! Actual first-crossing histories: the cutoff and slope decision is
made at the start, while previously retained points are available before
any data of the new lag row are used. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory ProbabilityTheory Panel.Commit Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {H : Set E} {η : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {n m r : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def stageOK (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n c : ℕ) (z : ℝ) (_ s : ℕ) : Set Ω :=
  if s≤c ∧ n-outerCutoff n (2/(η*sqrt n))<s then {w | midpointSlope o hη (n-s) (W s w)≤z} else ∅

omit [IsProbabilityMeasure P] in
theorem stageOK_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {c : ℕ} (hc : c≤n) (z : ℝ) (i s : ℕ) : MeasurableSet[run.filtration s] (stageOK o hη W n c z i s) := by
  unfold stageOK
  split_ifs with h
  · exact measurableSet_le (run.midpointSlope_data p o hη (n-s) (h.1.trans hc)).2.1 measurable_const
  · exact @MeasurableSet.empty Ω (run.filtration s)

@[expose] noncomputable def stageTime (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n c : ℕ) (L h : ℝ) (j : ℕ) : Ω → ℕ :=
  firstCross (forecastValue o hη W n) c (2*L+(j+1)*h)

@[expose] noncomputable def stageActive (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n Q r c : ℕ) (L h z : ℝ) (i : Fin m) (s : ℕ) : Set Ω :=
  activeCell (fun k : Fin m ↦ stageTime o hη W n c L h k.val)
    (fun k ↦ stageOK o hη W n c z k.val) (fun _ ↦ stageClose n Q r L) i s

omit [IsProbabilityMeasure P] in
theorem stageActive_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {c : ℕ} (hc : c≤n) (Q r : ℕ) (L h z : ℝ) (i : Fin m) (s : ℕ) :
    MeasurableSet[run.filtration s] (stageActive o hη W n Q r c L h z i s) :=
  activeCell_adapted _ _ (fun _ ↦ run.first_forecast_crossing_stopping p o hη hc _) _
    (fun _ ↦ stageOK_adapted run p o hη hc z _) _ _ _

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem stageActive_slope (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n Q r c : ℕ) (L h z : ℝ) (i : Fin m) (s : ℕ) {w : Ω}
    (hw : w∈stageActive o hη W n Q r c L h z i s) :
    midpointSlope o hη (n-s) (W s w)≤z := by
  have he := hw.1
  have hy := (hw.2 i le_rfl).2.1
  rw [he] at hy
  unfold stageOK at hy
  dsimp only at hy
  split_ifs at hy with hx
  · exact hy
  · exact hy.elim

variable (ν : BankIndex m n → Measure (Fin (r+1) → ℕ)) [∀ i,IsProbabilityMeasure (ν i)]
@[expose] noncomputable def stagePrefix (g : (j : ℕ) → Data E (r+1) j → E)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (x₀ : H) (W : ℕ → Ω → H)
    (m n Q c : ℕ) (L h : ℝ) (i s : ℕ) : Ω × Bank m n (r+1) → Fin i → E :=
  panelPrefix g (stageTime o hη (fun a ↦ W a ∘ Prod.fst) n c L h) c (stageAnchor n L)
    (stageClose n Q (r+1) L) (stageCenter o hη W m n (r+1) L)
    (fun k a ↦ stageRecord o hη x₀ W m n Q (r+1) k a L h) x₀ i s

theorem stagePrefix_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (g : (j : ℕ) → Data E (r+1) j → E) (hg : ∀ j,Measurable (g j)) {Q : ℕ} {L : ℝ} (hQ : 0<Q)
    (hL : 1≤L) (hk : cutoff n Q (r+1) L<n) (h : ℝ) (i s : ℕ) :
    Measurable[(pastRun ν run stageOf i).filtration (stageAnchor n L s)]
      (stagePrefix g o hη x₀ W m n Q (n-cutoff n Q (r+1) L) L h i s) := by
  let R := pastRun ν run stageOf i
  apply panelPrefix_adapted R.filtration g hg _ (fun _ ↦ R.first_forecast_crossing_stopping p o hη (Nat.sub_le ..) _)
  · exact fun a ha ↦ (stage_dates hQ hL hk ha).2.2.2.1
  · exact fun a ha ↦ (stage_dates hQ hL hk ha).2.2.2.1.trans (stage_dates hQ hL hk ha).2.2.2.2.1
  · exact fun j _ a _ ↦ stageCenter_adapted ν run o hη L i j a
  · exact fun j hj a ha ↦ stageRecord_adapted ν run p o hη Q L h hj
      ((stage_dates hQ hL hk ha).2.2.2.1.trans (stage_dates hQ hL hk ha).2.2.2.2.1)

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem stagePrefix_mem (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (x₀ : H)
    (W : ℕ → Ω → H) (hH : Convex ℝ H) (g : (j : ℕ) → Data E (r+1) j → E)
    (hg : ∀ j p,Certifies H (populationRisk μ loss) p (g j p))
    (m n Q c : ℕ) (L h : ℝ) (i s : ℕ) (w : Ω × Bank m n (r+1)) (b : Fin i) :
    stagePrefix g o hη x₀ W m n Q c L h i s w b∈H := by
  unfold stagePrefix panelPrefix
  rw [repSeq]
  apply convexHull_min _ hH (hg _ _).1
  rintro y ⟨k,rfl⟩
  dsimp only
  unfold readBy
  split_ifs
  · exact stageRecord_mem .. 
  · exact x₀.2

end LastIterate.Cross

