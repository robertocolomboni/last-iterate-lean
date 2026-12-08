module

public import LastIterate.ExcursionData

/-! Previously revealed, independent auxiliary randomness may be added
to a run's seed without changing the learner or its iid sample laws.
Joint independence from the seed AND all data is essential here. -/

public section
namespace LastIterate
open Set MeasureTheory ProbabilityTheory

variable {Ω Z E : Type*} {bank : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [NormedAddCommGroup E]
    {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η G : ℝ}
    {P : Measure Ω} {n : ℕ} {seed : InitialInformation Ω} {W : ℕ → Ω → H}
    {samples : ℕ → Ω → Z} {x₀ : H} [MeasurableSpace E]

@[expose] def InitialInformation.withBank (seed : InitialInformation Ω) (bank : MeasurableSpace Ω) :
    InitialInformation Ω := ⟨seed.field⊔bank⟩

theorem FiniteSampleRun.with_independent_bank (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples)
    (hb : bank≤mΩ)
    (hind : Indep bank (seed.field ⊔ ⨆ i : Fin n, mZ.comap (samples i.val)) P) :
    FiniteSampleRun P μ H loss η G n x₀ (seed.withBank bank) W samples := by
  let X := fun i : Fin n ↦ mZ.comap (samples i.val)
  let Y := fun k : Option (Fin n) ↦ k.elim seed.field X
  let g := fun k : Option (Option (Fin n)) ↦ k.elim bank Y
  have hY : iIndep Y P := iIndep_with_seed run.iid_independent.iIndep run.seed_independent
  have hbank : Indep bank (⨆ k,Y k) P := by
    refine indep_of_indep_of_le hind le_rfl (iSup_le (fun k ↦ ?_))
    cases k with
    | none => exact le_sup_left
    | some i => exact (le_iSup X i).trans le_sup_right
  have hg : iIndep g P := iIndep_with_seed hY hbank
  let left : Set (Option (Option (Fin n))) := {none,some none}
  let right : Set (Option (Option (Fin n))) := range (fun i : Fin n ↦ some (some i))
  have hdis : Disjoint left right := by
    apply Set.disjoint_left.mpr
    rintro k hk ⟨i,rfl⟩
    simp [left] at hk
  have hle k : g k≤mΩ := by
    rcases k with _|(_|i)
    · exact hb
    · exact run.seed_le
    · exact (run.observed i).comap_le
  have hjoin := indep_iSup_of_disjoint hle hg hdis
  refine ⟨sup_le run.seed_le hb,run.observed,run.iid_independent,run.law,?_,run.initial,?_,run.steps⟩
  · apply indep_of_indep_of_le hjoin
    · refine sup_le ?_ ?_
      · exact le_iSup_of_le (some none) (le_iSup_of_le (show some none∈left by simp [left]) le_rfl)
      · exact le_iSup_of_le none (le_iSup_of_le (show none∈left by simp [left]) le_rfl)
    · exact iSup_le fun i ↦ le_iSup_of_le (some (some i)) (le_iSup_of_le (show some (some i)∈right from ⟨i,rfl⟩) le_rfl)
  · intro i hi
    exact (run.adapted i hi).mono (sup_le_sup_right le_sup_left _) le_rfl

end LastIterate
