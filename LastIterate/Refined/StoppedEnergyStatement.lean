module
public import LastIterate.Refined.FirstMarkov
public import LastIterate.Refined.EnvelopeVariation
public import LastIterate.Refinement.Energy
public import LastIterate.Localization.MeanRoom
/-! Public first-opening conditional expectation, with the physical eta
factor and all irrevocably recorded intervals, even if later rejected. -/
@[expose] public section
namespace LastIterate.Refined
open Set Filter Real MeasureTheory ProbabilityTheory Cross Refinement LastIterate.Localization
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ}
    {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem record_bottom (ℱ : Filtration ℕ mΩ) :
    recordFiltration ℱ (fun _ ↦ ⊥) (fun _ ↦ bot_le)=ℱ := by
  apply Filtration.ext
  funext s
  change ℱ s⊔(⨆ (j : ℕ) (_ : j≤s),(⊥ : MeasurableSpace Ω))=ℱ s
  simp

noncomputable def radiusEnergy (B : ℝ) := energyConstant (max 20 B) ((4380000*sqrt 2)^2) ((4380000*sqrt 4)^4)

theorem actual_stopped_energy (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hd : 0<d) {Q r : ℕ} (hQ : 0<Q) {L h z B : ℝ} (hL : 1≤L) (hk : cutoff n Q r L<n) (hh : 0≤h)
    (hz : 16*z≤L) (hzL : z≤L) (hspan : log (span Q r)≤B*d) :
    let m := 20*d
    let c := n-cutoff n Q r L
    let τ := ordinaryTimes o hη W n m c L h
    let A := ⋃ j : Fin (c+1),firstCell τ ⟨0,by dsimp [m];omega⟩ (stageOK o hη W n c z 0) j.val
    let J := activeRecords run p o hη m hQ hL hk h z
    let E := J.energy (terminalEnvelope o hη W n)
    ∃ hstop : IsStoppingTime run.filtration (fun w ↦ (τ ⟨0,by dsimp [m];omega⟩ w:WithTop ℕ)),
      MeasurableSet[hstop.measurableSpace] A ∧
      P[fun w ↦ η*E w | hstop.measurableSpace]≤ᵐ[P] fun _ ↦ η*(radiusEnergy B*dimPenalty d) := by
  intro m c τ A J E
  have hm : 0<m := by dsimp [m];omega
  obtain ⟨hstop,_,hA,hinit,hfirst⟩ := actual_first run p o hη hm hQ hL hk hh hz
  have hgeom w := activeRecords_geom (m := m) (h := h) (z := z) run p o hη hQ hL hk w
  let τ₀ := τ ⟨0,hm⟩
  have Hind : Indep (run.filtration n) (⊥ : MeasurableSpace Ω) P := indep_bot_right _
  have hener := energy_stopped run p hη o (fun _ ↦ ⊥) (fun _ ↦ bot_le) (U := ⊥) bot_le (fun _ ↦ bot_le) Hind
  generalize he : recordFiltration run.filtration (fun _ ↦ ⊥) (fun _ ↦ bot_le)=G at hener
  have heq : G=run.filtration := he.symm.trans (record_bottom _)
  rw [heq] at hener
  have hs (w) : ((J.dates w).card:ℝ)≤(max 20 B)*d := by
    have hh₁ : ((J.dates w).card:ℝ)≤m := Nat.cast_le.mpr (hgeom w).1
    have hh₂ : (m:ℝ)=20*d := by dsimp only [m];push_cast;rfl
    exact hh₁.trans (hh₂ ▸ mul_le_mul_of_nonneg_right (le_max_left 20 B) (Nat.cast_nonneg d))
  have hall := hener J τ₀ hstop (fun s w l k hp ↦ (hinit s w l k hp).1) hd
    (max 20 B) ((4380000*sqrt 2)^2) ((4380000*sqrt 4)^4) (by positivity) (by positivity) hs
    (fun w s l k hp ↦ ((hgeom w).2.1 s l k hp).trans (hspan.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg d))))
    (fun w s t hst l k l' k' hp hp' _ ↦ ((hgeom w).2.2 s t hst l k l' k' hp hp').2)
    (fun s l k j hj hjk ↦ activeRecords_moments run p o hη hQ hL hk hzL s l k j hj hjk)
  have hCE : P[E|hstop.measurableSpace]≤ᵐ[P] (fun _ ↦ radiusEnergy B*dimPenalty d) := hall.1
  refine ⟨hstop,hA,?_⟩
  have he := condExp_smul (μ:=P) η E hstop.measurableSpace
  filter_upwards [he,hCE] with w hh h
  exact hh.le.trans (mul_le_mul_of_nonneg_left h hη.le)
end LastIterate.Refined

