module
public import LastIterate.Refined.OrdinaryHits
public import LastIterate.Refined.RadiusMoments

/-! Instantiate all predictable and moment hypotheses of the recorded
energy estimate on the learner's ordinary history. The endpoints are the
actual dyadic deterministic functions of the start. -/
@[expose] public section
namespace LastIterate.Refined
open Set Filter Real MeasureTheory ProbabilityTheory Panel Refinement Cross
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ}
    {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    {m Q r : ℕ} {L h z : ℝ}

noncomputable def ordinaryTimes (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n m c : ℕ) (L h : ℝ) (i : Fin m) := stageTime o hη W n c L h i.val

noncomputable def activeRecords (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (m : ℕ) {Q r : ℕ} (hQ : 0<Q) {L : ℝ} (hL : 1≤L) (hk : cutoff n Q r L<n) (h z : ℝ) :
    IntervalRecords run.filtration n :=
  let c := n-cutoff n Q r L
  let τ := ordinaryTimes o hη W n m c L h
  let good := stageOK o hη W n c z 0
  openingRecords run.filtration n (hits τ c) good (fun s ↦ n-stopT n Q r L s)
    (stopT n Q r L) (stopJ n L)
    (hits_measurable _ _ (fun _ ↦ run.first_forecast_crossing_stopping p o hη (Nat.sub_le ..) _) c)
    (stageOK_adapted run p o hη (Nat.sub_le ..) z 0)
    (fun s _ hh _ ↦ by
      obtain ⟨ht,hTJ,hhf,_⟩ := stop_room hQ hL hk hh.1
      exact ⟨ht,hTJ,by have := hh.1;omega⟩)

omit [IsProbabilityMeasure P] in
theorem activeRecords_exact (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hQ : 0<Q) (hL : 1≤L) (hk : cutoff n Q r L<n) (s l k : ℕ) (w : Ω) :
    let c := n-cutoff n Q r L
    let τ := ordinaryTimes o hη W n m c L h
    let I := opening n (hits τ c) (stageOK o hη W n c z 0) (fun v ↦ n-stopT n Q r L v)
    (activeRecords run p o hη m hQ hL hk h z).pick s w=some (l,k) ↔
      w∈I s ∧ stopT n Q r L s=l ∧ stopJ n L s=k := by
  classical
  intro c τ I
  change (if w∈I s then some (stopT n Q r L s,stopJ n L s) else none)=some (l,k) ↔ _
  by_cases hw : w∈I s <;> simp [hw]

omit [IsProbabilityMeasure P] in
theorem activeRecords_geom (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hQ : 0<Q) (hL : 1≤L) (hk : cutoff n Q r L<n) (w : Ω) :
    let J := activeRecords run p o hη m hQ hL hk h z
    (J.dates w).card≤m ∧ (∀ s l k,J.pick s w=some (l,k) → log ((k:ℝ)/l)≤log (span Q r)) ∧
    ∀ s v,s<v → ∀ l k l' k', J.pick s w=some (l,k) → J.pick v w=some (l',k') → n-l<v ∧ 2*k'≤l := by
  intro J
  refine ⟨?_,?_,?_⟩
  · apply hits_records_count _ _ _ _ _ _ _
      (hits_measurable _ _ (fun _ ↦ run.first_forecast_crossing_stopping p o hη (Nat.sub_le ..) _) _)
      (stageOK_adapted run p o hη (Nat.sub_le ..) z 0)
    intro s _ hh _
    obtain ⟨ht,hTJ,hhf,_⟩ := stop_room hQ hL hk hh.1
    exact ⟨ht,hTJ,by have := hh.1;omega⟩
  · intro s l k hp
    obtain ⟨hw,rfl,rfl⟩ := (activeRecords_exact run p o hη hQ hL hk ..).mp hp
    obtain ⟨ht,htj,_,_,_,_,hb,_⟩ := stop_room hQ hL hk hw.2.1.1
    have hp : (0:ℝ)<stopT n Q r L s := Nat.cast_pos.mpr ht
    apply log_le_log (div_pos (Nat.cast_pos.mpr (ht.trans_le htj)) hp)
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast hb
  · intro s v hlt l k l' k' hp hp'
    obtain ⟨hw,rfl,rfl⟩ := (activeRecords_exact run p o hη hQ hL hk ..).mp hp
    obtain ⟨hw',rfl,rfl⟩ := (activeRecords_exact run p o hη hQ hL hk ..).mp hp'
    exact stop_separation hQ hL hk hlt hw hw'

theorem activeRecords_moments (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hQ : 0<Q) (hL : 1≤L) (hk : cutoff n Q r L<n) (hz : z≤L) (s l k j : ℕ) (hj : 0<j) (hjk : j≤k) :
    let J := activeRecords run p o hη m hQ hL hk h z
    let R := rowRadius (scaleObjective o hη) (scaledPath η W) n j
    ∀ᵐ w ∂P,J.pick s w=some (l,k) →
      P[fun v ↦ R v^2 | run.filtration s] w≤(4380000*sqrt 2)^2*j ∧
      P[fun v ↦ R v^4/(j:ℝ)^2 | run.filtration s] w≤(4380000*sqrt 4)^4 := by
  intro J R
  let I := {w | J.pick s w=some (l,k)}
  by_cases he : I.Nonempty
  · obtain ⟨w₀,hw₀⟩ := he
    obtain ⟨h₀,_,hek⟩ := (activeRecords_exact run p o hη hQ hL hk s l k w₀).mp hw₀
    have hs := h₀.2.1.1
    have hN : cutoff n Q r L≤n-s := by omega
    obtain ⟨_,_,hJL,hhalf,_⟩ := dyadic_room hQ hL hk hN
    change stopJ n L s≤largeLag (n-s) L at hJL
    change 2*stopJ n L s≤n-s at hhalf
    have hstart (w) (hw : w∈I) : midpointSlope o hη (n-s) (W s w)≤L := by
      obtain ⟨ho,_,_⟩ := (activeRecords_exact run p o hη hQ hL hk s l k w).mp hw
      have hg := ho.2.2
      unfold stageOK at hg
      split_ifs at hg
      · exact le_trans hg hz
      · exact hg.elim
    exact (rowRadius_energy_inputs run p o hη hj (by omega) (by omega : s+(n-s)=n)
      (zero_le_one.trans hL) (hjk.trans (hek ▸ hJL)) I hstart).2.2
  · exact .of_forall fun w hw ↦ False.elim (he ⟨w,hw⟩)

end LastIterate.Refined
