module
public import LastIterate.Refined.Provisional
public import LastIterate.Refined.Records
public import LastIterate.Cross.StagePanel

/-! The actual closing decision: the level must really open, the entire
forecast displacement up to close must stay inside the allowed spacing,
and the independently sampled row must contain a low-risk candidate. -/
@[expose] public section
namespace LastIterate.Refined
open Set Real MeasureTheory ProbabilityTheory Cross Panel.Commit
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n m Q r c : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

noncomputable def levelOpen (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n Q r c : ℕ) (L h z : ℝ) (i : Fin m) (s : ℕ) : Set Ω :=
  let τ := fun i : Fin m ↦ stageTime o hη W n c L h i.val
  {w | τ i w=s} ∩ opening n (hits τ c) (stageOK o hη W n c z 0) (fun a ↦ n-stopT n Q r L a) s

omit [IsProbabilityMeasure P] in
theorem levelOpen_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hc : c≤n) (Q r : ℕ) (L h z : ℝ) (i : Fin m) (s : ℕ) :
    MeasurableSet[run.filtration s] (levelOpen o hη W n Q r c L h z i s) := by
  let τ := fun i : Fin m ↦ stageTime o hη W n c L h i.val
  have hτ j : IsStoppingTime run.filtration (fun w ↦ (τ j w:WithTop ℕ)) := run.first_forecast_crossing_stopping p o hη hc _
  exact ((by simpa using (hτ i).measurableSet_eq_of_countable s :
    MeasurableSet[run.filtration s] {w | τ i w=s})).inter
    (opening_measurable (hits_measurable _ τ hτ c) (stageOK_adapted run p o hη hc z 0) s)

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem levelOpen_slope (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {L h z : ℝ} {i : Fin m} {s : ℕ} {w : Ω}
    (hw : w∈levelOpen o hη W n Q r c L h z i s) : midpointSlope o hη (n-s) (W s w)≤z := by
  have hg := hw.2.2.2
  unfold stageOK at hg
  split_ifs at hg
  · exact hg
  · exact hg.elim

noncomputable def acceptCell (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n Q r c : ℕ) (L h z v : ℝ) (K : Fin m → ℕ → Ω → Fin r → ℕ)
    (i : Fin m) (s : ℕ) : Set Ω :=
  let t := stopT n Q r L s
  levelOpen o hη W n Q r c L h z i s ∩ {w | forecastVariation o hη W n s (n-s-t) w≤v} ∩
    ⋃ b,passCandidate o hη W n s t (K i t) h b

omit [IsProbabilityMeasure P] in
theorem variation_at_close (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s t : ℕ} (hs : s≤n-t) :
    Measurable[run.filtration (n-t)] (forecastVariation o hη W n s (n-s-t)) := by
  have hm (i) (hi : i≤n-t) := (run.forecastValue_adapted p o hη (hi.trans (Nat.sub_le ..)) n).mono (run.filtration.mono hi) le_rfl
  let _ := run.filtration (n-t)
  exact Finset.measurable_range_sup'' fun j (hj : j≤n-s-t) ↦
    continuous_abs.measurable.comp ((hm (s+j) (by omega)).sub (hm s hs))

omit [IsProbabilityMeasure P] in
theorem accept_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hc : c≤n) (L h z v : ℝ) (K : Fin m → ℕ → Ω → Fin r → ℕ) (i : Fin m) (s : ℕ)
    (hs : s≤n-stopT n Q r L s) (hK : Measurable[run.filtration (n-stopT n Q r L s)] (K i (stopT n Q r L s))) :
    MeasurableSet[run.filtration (n-stopT n Q r L s)] (acceptCell o hη W n Q r c L h z v K i s) := by
  let t := stopT n Q r L s
  have ho : MeasurableSet[run.filtration (n-t)] (levelOpen o hη W n Q r c L h z i s) :=
    run.filtration.mono hs _ (levelOpen_adapted run p o hη hc Q r L h z i s)
  have hvm := variation_at_close run p o hη hs
  have hpoint := sampledPoint_measurable run t (K i t) hK
  have hr := (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith (by norm_num)).continuousOn).measurable
  have hV := (run.forecastValue_adapted p o hη (hs.trans (Nat.sub_le ..)) n).mono (run.filtration.mono hs) le_rfl
  let := run.filtration (n-t)
  have hv := measurableSet_le hvm (measurable_const (a := v))
  refine (ho.inter hv).inter (MeasurableSet.iUnion fun b ↦ ?_)
  exact measurableSet_le (((hr.comp (hpoint b)).sub_const _).div_const _) (hV.add_const _)

end LastIterate.Refined
