module
public import LastIterate.Refined.Records

/-! The first starting event is known at the ordinary lowest-level
stopping time, including the sentinel for no hit. This is the precise
sigma-field used to localize the energy Markov bound. -/
@[expose] public section
namespace LastIterate.Refined
open Set Real MeasureTheory ProbabilityTheory Filter Cross
variable {Ω : Type*} {m c : ℕ} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}

theorem first_measurable_at_stop (τ : Fin m → Ω → ℕ) (i₀ : Fin m) (hτ : IsStoppingTime ℱ (fun w ↦ (τ i₀ w : WithTop ℕ)))
    (good : ℕ → Set Ω) (hg : ∀s,MeasurableSet[ℱ s] (good s)) :
    MeasurableSet[hτ.measurableSpace] (⋃ j : Fin (c+1),firstCell τ i₀ good j.val) := by
  apply MeasurableSet.iUnion
  intro j
  have h := hτ.measurableSet_inter_eq_iff (good j.val) j.val
  have hm := (hg j.val).inter (hτ.measurableSet_eq_of_countable j.val)
  simpa [firstCell,inter_comm] using h.mpr hm

variable {Z : Type*} [mΩ' : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Refinement.Euc d)} {loss : Refinement.Euc d → Z → ℝ}
    {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem actual_first (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hm : 0<m) {Q r : ℕ} (hQ : 0<Q) {L h z : ℝ} (hL : 1≤L) (hk : cutoff n Q r L<n) (hh : 0≤h)
    (hz : 16*z≤L) :
    let c := n-cutoff n Q r L
    let τ := ordinaryTimes o hη W n m c L h
    let good := stageOK o hη W n c z 0
    let τ₀ := τ ⟨0,hm⟩
    let A := ⋃ j : Fin (c+1),firstCell τ ⟨0,hm⟩ good j.val
    let J := activeRecords run p o hη m hQ hL hk h z
    ∃ hstop : IsStoppingTime run.filtration (fun w ↦ (τ₀ w:WithTop ℕ)),
      (∀w,τ₀ w≤n) ∧ MeasurableSet[hstop.measurableSpace] A ∧
      (∀ s w l k,J.pick s w=some (l,k) → τ₀ w≤s ∧ w∈A) ∧
      P.real A≤2*P.real {w | L≤forecastValue o hη W n n w} := by
  intro c τ good τ₀ A J
  let i₀ : Fin m := ⟨0,hm⟩
  have hcn : c<n := by
    have := (cutoff_bounds (r := r) (by omega : 0<n) hQ (zero_le_one.trans hL)).1
    dsimp [c];omega
  have hst : IsStoppingTime run.filtration (fun w ↦ (τ₀ w:WithTop ℕ)) :=
    run.first_forecast_crossing_stopping p o hη hcn.le _
  have hgm := stageOK_adapted run p o hη hcn.le z 0
  have hmon (i : Fin m) (w : Ω) : τ i₀ w≤τ i w := by
    apply firstCross_mono
    change 2*L+((0:ℕ)+1:ℝ)*h≤2*L+(i.val+1)*h
    norm_num1
    have hI : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
    nlinarith only [mul_nonneg hI hh]
  refine ⟨hst,fun w ↦ (firstCross_le (V := forecastValue o hη W n) (w := w) (c := c)
    (h := 2*L+((0:ℕ)+1:ℝ)*h) (Or.inl rfl)).trans (show c+1≤n by omega),
    first_measurable_at_stop τ i₀ hst good hgm,?_,?_⟩
  · intro s w l k hp
    obtain ⟨ho,_,_⟩ := (activeRecords_exact run p o hη hQ hL hk s l k w).mp hp
    obtain ⟨i,he⟩ := ho.2.1.2
    exact ⟨he ▸ hmon i w,opening_in_first hmon (ho.2.1.1.trans hcn.le) ho⟩
  · apply first_open_probability run p o hη hcn τ₀ (fun j ↦ firstCell τ i₀ good j.val) _ (fun _ _ h ↦ h.1) hz
    · intro i w hw
      have hs : i.val≤c := Nat.le_of_lt_succ i.2
      obtain hbad | hh' := firstCross_spec (forecastValue o hη W n) c (2*L+((0:ℕ)+1:ℝ)*h) w
      · have hdate := hw.1
        change firstCross (forecastValue o hη W n) c (2*L+((0:ℕ)+1:ℝ)*h) w=i.val at hdate
        omega
      · have hdate := hw.1
        change firstCross (forecastValue o hη W n) c (2*L+((0:ℕ)+1:ℝ)*h) w=i.val at hdate
        rw [hdate] at hh'
        norm_num1 at hh'
        linarith only [hh'.2,hh]
    · intro i w hw
      have hg := hw.2
      dsimp only [good,stageOK] at hg
      split_ifs at hg
      · exact hg
      · exact hg.elim
    · intro i
      have ht : MeasurableSet[run.filtration i.val] {w | τ₀ w=i.val} := by
        simpa using hst.measurableSet_eq_of_countable i.val
      exact ht.inter (hgm i.val)

end LastIterate.Refined
