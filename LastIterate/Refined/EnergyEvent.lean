module
public import LastIterate.Refined.StoppedEnergyStatement

/-! Apply the actual stopped grid energy theorem to the permanent ordinary
records before introducing the independent acceptance bank. The energy and
first event use only the learner, so no conditioning is transferred across
a sigma-field which sees the bank. -/
@[expose] public section
namespace LastIterate.Refined
open Set Filter Real MeasureTheory ProbabilityTheory Cross Refinement LastIterate.Localization
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ}
    {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem actual_energy (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hd : 0<d) {Q r : ℕ} (hQ : 0<Q) {L h z B : ℝ} (hL : 1≤L) (hk : cutoff n Q r L<n) (hh : 0≤h)
    (hz : 16*z≤L) (hzL : z≤L) (hspan : log (span Q r)≤B*d) {q : ℝ} (hq : 0<q) :
    let m := 20*d
    let c := n-cutoff n Q r L
    let τ := ordinaryTimes o hη W n m c L h
    let A := ⋃ j : Fin (c+1),firstCell τ ⟨0,by dsimp [m];omega⟩ (stageOK o hη W n c z 0) j.val
    let J := activeRecords run p o hη m hQ hL hk h z
    let E := J.energy (terminalEnvelope o hη W n)
    MeasurableSet A ∧ Integrable E P ∧ (∀w,0≤E w) ∧ (∀w,w∉A → E w=0) ∧
      P.real A≤2*P.real {w | L≤forecastValue o hη W n n w} ∧
      P.real {w | q≤E w}≤(radiusEnergy B*dimPenalty d/q)*P.real A := by
  intro m c τ A J E
  have hm : 0<m := by dsimp [m];omega
  obtain ⟨hstop,_,hA,hinit,hfirst⟩ := actual_first run p o hη hm hQ hL hk hh hz
  obtain ⟨_,_,hphysical⟩ := actual_stopped_energy run p o hη hd hQ hL hk hh hz hzL hspan
  have hcE : P[fun w ↦ η*E w|hstop.measurableSpace]≤ᵐ[P]
      fun _ ↦ η*(radiusEnergy B*dimPenalty d) := hphysical
  have hCE : P[E|hstop.measurableSpace]≤ᵐ[P] (fun _ ↦ radiusEnergy B*dimPenalty d) := by
    have he := condExp_smul (μ:=P) η E hstop.measurableSpace
    filter_upwards [hcE,he] with w hw heq
    have hi : η*P[E|hstop.measurableSpace] w≤η*(radiusEnergy B*dimPenalty d) :=
      heq.symm.le.trans hw
    exact (mul_le_mul_iff_right₀ hη).mp hi
  let X := scaledPath η W
  have hx w : X n w∈scaleDomain η H := by simp [X,scaledPath,scaleDomain,smul_smul,hη.ne']
  have hxm : Measurable (X n) := ((scaledPath_adapted run (fun _ ↦ ⊥) (fun _ ↦ bot_le) le_rfl).mono
    ((recordFiltration _ _ _).le n) le_rfl)
  have hi : Integrable E P := J.energy_integrable _ (fun l k hl hlk _ ↦
    (envelopeDiff_memLp (scaleObjective o hη) (scaled_population_lip p hη) hxm hx
      (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hlk)).integrable (by norm_num))
  have hnn w : 0≤E w := by
    apply Finset.sum_nonneg
    intro s _
    cases hp : J.pick s w with
    | none => simp [IntervalRecords.energyAt,hp]
    | some x =>
      obtain ⟨l,k⟩ := x
      obtain ⟨hl,hlk,_⟩ := J.valid _ _ _ _ hp
      exact (by simpa [IntervalRecords.energyAt,hp] using sub_nonneg.mpr (terminalEnvelope_antitone o hη W n hl hlk w))
  have hz₀ w (hw : w∉A) : E w=0 := by
    apply Finset.sum_eq_zero
    intro s _
    cases hp : J.pick s w with
    | none => simp [IntervalRecords.energyAt,hp]
    | some x =>
      obtain ⟨l,k⟩ := x
      exact (hw (hinit s w l k hp).2).elim
  exact ⟨hstop.measurableSpace_le _ hA,hi,hnn,hz₀,hfirst,
    first_weighted_markov hstop.measurableSpace_le hA hi (Eventually.of_forall hnn) hz₀ hq
      (hCE.mono (fun _ h _ ↦ h))⟩

end LastIterate.Refined
