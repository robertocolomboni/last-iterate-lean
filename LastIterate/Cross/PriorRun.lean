module

public import LastIterate.Cross.LagBank

/-! At a fixed level the learner may use all earlier lag rows for its
comparators. The current row remains independent of the joint seed and
the entire observation tuple, not merely of one or the other. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory ProbabilityTheory

variable {Ω ι B Z E : Type*} [mΩ : MeasurableSpace Ω] [mB : MeasurableSpace B] [Fintype ι]
    [mZ : MeasurableSpace Z] [NormedAddCommGroup E] [MeasurableSpace E] {H : Set E}
    {μ : Measure Z} {loss : E → Z → ℝ} {η G : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (ν : ι → Measure B) [∀ i,IsProbabilityMeasure (ν i)]

@[expose] def priorSeed (seed : InitialInformation Ω) (stage : ι → ℕ) (s : ℕ) :
    InitialInformation (Ω × (ι → B)) := (seed.pullback Prod.fst).withBank (priorBank stage s)

theorem pastRun (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (stage : ι → ℕ) (s : ℕ) :
    FiniteSampleRun (P.prod (Measure.pi ν)) μ H loss η G n x₀ (priorSeed seed stage s)
      (fun j ↦ W j ∘ Prod.fst) (fun j ↦ samples j ∘ Prod.fst) := by
  apply (run.pullback (measurePreserving_fst (ν := Measure.pi ν))).with_independent_bank
  · exact (priorBank_le_snd stage s).trans measurable_snd.comap_le
  · refine indep_of_indep_of_le (priorBank_independent (P := P) ν stage s) le_rfl
      (sup_le (MeasurableSpace.comap_mono run.seed_le) (iSup_le (fun j ↦ ?_)))
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (run.observed j).comap_le

theorem currentRow_indep_experiment (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples)
    (stage : ι → ℕ) (i : ι) :
    Indep ((priorSeed (B := B) seed stage (stage i)).field ⊔
      ⨆ j : Fin n, mZ.comap (samples j.val ∘ Prod.fst)) (mB.comap (bankRow i)) (P.prod (Measure.pi ν)) := by
  apply indep_of_indep_of_le (bankRow_fresh (P := P) ν stage i) _ le_rfl
  refine sup_le (sup_le_sup_right (MeasurableSpace.comap_mono run.seed_le) _) (iSup_le fun j ↦ ?_)
  rw [← MeasurableSpace.comap_comp]
  exact (MeasurableSpace.comap_mono (run.observed j).comap_le).trans le_sup_left

end LastIterate.Cross
