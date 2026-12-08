module
public import LastIterate.AverageExpectation
import all LastIterate.PopulationRisk

/-! Two prose assertions in the statistical setup: degeneracy permits
returning the public starting point; a fresh sample loss at the OLD point
is conditionally unbiased without assuming the loss is bounded. -/
@[expose] public section
namespace LastIterate
open Set MeasureTheory ProbabilityTheory
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η G D : ℝ} {n : ℕ}

theorem PopulationLossOn.zero_initial_when_degenerate [ProperSpace E]
    (p : PopulationLossOn H μ loss G) (hG : 0≤G) (hH : IsClosed H)
    (hatt : ∃ u∈H, IsMinOn (populationRisk μ loss) H u) (x₀ : H)
    (hi : Metric.infDist (x₀:E) (riskMinimizers H μ loss) ≤ D) (hz : D=0 ∨ G=0) :
    excessRisk H μ loss x₀ = 0 := by
  have hu := p.excessRisk_le_of_infDist_le hG hH hatt x₀.2 hi
  apply le_antisymm _ (excessRisk_nonneg x₀.2 hatt)
  rcases hz with rfl|rfl <;> simpa using hu

theorem FiniteSampleRun.raw_fresh_risk {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) (p : PopulationLossOn H μ loss G)
    (hη : 0≤η) (hG : 0≤G) (i : Fin n) :
    IndepFun (W i.val) (z i.val) P ∧ Integrable (fun ω ↦ loss (W i.val ω) (z i.val ω)) P ∧
    P[fun ω ↦ loss (W i.val ω) (z i.val ω) |
       sampleHistory seed.field (fun j : Fin n ↦ mZ.comap (z j.val)) i.val] =ᵐ[P]
         fun ω ↦ populationRisk μ loss (W i.val ω) := by
  have hle (j : Fin n) := measurable_iff_comap_le.mp (run.observed j)
  have hm := sampleHistory_le run.seed_le hle i.val
  have hw := run.adapted i.val i.isLt.le
  have hi := sampleHistory_indep run.seed_le hle run.iid_independent.iIndep run.seed_independent i
  have h₀ : ∀ᵐ ω ∂P, ‖(W 0 ω:E)-x₀‖≤0 := run.initial.mono fun ω hh ↦ by simp [hh]
  have hgap := integrable_sample_gap p hη hG i.isLt.le (hw.mono hm le_rfl) (run.observed i) h₀ run.steps
  have hslice : Measurable (loss (x₀:E)) :=
    p.joint_measurable.comp (measurable_const.prodMk measurable_id)
  have hbase : Integrable ((loss (x₀:E)) ∘ z i.val) P := by
    apply (integrable_map_measure hslice.aestronglyMeasurable (run.observed i).aemeasurable).mp
    rw [run.law i]
    exact p.integrable x₀.2
  have hl : Integrable (fun ω ↦ loss (W i.val ω) (z i.val ω)) P := by
    simpa only [Pi.add_def,Function.comp_apply,sub_add_cancel] using hgap.add hbase
  refine ⟨(IndepFun_iff_Indep ..).mpr (indep_of_indep_of_le hi hw.comap_le le_rfl),hl,?_⟩
  exact condExp_fresh_sample hm (run.observed i) hi (run.law i)
    (p.joint_measurable.comp ((hw.comp measurable_fst).prodMk measurable_snd)) hl
end LastIterate
