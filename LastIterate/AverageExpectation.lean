module

public import LastIterate.Averages
public import LastIterate.FreshSample
public import LastIterate.History
public import LastIterate.Localization
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! The expectation clause of Proposition `avg`, in the actual finite i.i.d.
sampling experiment. The martingale identity, integrability, and existence of
a comparator within D are derived, not inputs. The PAC clause is separate. -/

public section
namespace LastIterate
open MeasureTheory ProbabilityTheory

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η G D : ℝ} {n : ℕ}

/-- Initial information is data, not a replacement for the ambient measurable
space on which P lives. This wrapper keeps the two sigma-fields distinct. -/
structure InitialInformation (Ω : Type*) where
  field : MeasurableSpace Ω

/-- All statistical assumptions in this finite-data contract are input
assumptions of the manuscript. No independence or adaptation is required of
the values at indices beyond the horizon, which are only padding. -/
structure FiniteSampleRun (P : Measure Ω) (μ : Measure Z) (H : Set E) (loss : E → Z → ℝ)
    (η G : ℝ) (n : ℕ) (x₀ : H) (seed : InitialInformation Ω) (W : ℕ → Ω → H)
    (z : ℕ → Ω → Z) : Prop where
  seed_le : seed.field ≤ mΩ
  observed : ∀ i : Fin n, Measurable (z i.val)
  iid_independent : iIndepFun (fun i : Fin n ↦ z i.val) P
  law : ∀ i : Fin n, P.map (z i.val) = μ
  seed_independent : Indep seed.field (⨆ i : Fin n, mZ.comap (z i.val)) P
  initial : ∀ᵐ ω ∂P, W 0 ω = x₀
  adapted : ∀ t ≤ n, Measurable[sampleHistory seed.field (fun i : Fin n ↦ mZ.comap (z i.val)) t] (W t)
  steps : ∀ᵐ ω ∂P, HasSteps H (fun i ↦ (W i ω : E)) (fun i v ↦ loss v (z i ω)) η G n

variable {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [BorelSpace E] [ProperSpace E] [SecondCountableTopology E] in
/-- The two facts needed before summing the fresh increments. This version
derives both integrability and the conditional replacement inside the same
finite experiment, instead of supplying them as hypotheses. -/
theorem FiniteSampleRun.observed_increment (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hη : 0 ≤ η) (hG : 0 ≤ G) (u : H)
    (hmin : IsMinOn (populationRisk μ loss) H u) (hd : ‖(x₀:E) - u‖ ≤ D) (i : Fin n) :
    Integrable (fun ω ↦ loss (W i.val ω) (z i.val ω) - loss u (z i.val ω)) P ∧
    P[fun ω ↦ loss (W i.val ω) (z i.val ω) - loss u (z i.val ω) |
       sampleHistory seed.field (fun j : Fin n ↦ mZ.comap (z j.val)) i.val] =ᵐ[P]
       fun ω ↦ excessRisk H μ loss (W i.val ω) := by
  have hle (j : Fin n) := measurable_iff_comap_le.mp (run.observed j)
  have hm := sampleHistory_le run.seed_le hle i.val
  have hw := run.adapted i.val i.isLt.le
  have hdist : ∀ᵐ ω ∂P, ‖(W 0 ω:E) - u‖ ≤ D := by
    filter_upwards [run.initial] with ω h
    rwa [h]
  have hB := integrable_sample_gap p hη hG i.isLt.le (hw.mono hm le_rfl)
    (run.observed i) hdist run.steps
  exact ⟨hB, p.condExp_loss_sub_eq_excessRisk hm (run.observed i)
    (sampleHistory_indep run.seed_le hle run.iid_independent.iIndep run.seed_independent i)
    (run.law i) (W i.val) hw u hmin hB⟩

theorem PopulationLossOn.expected_average_le
    (p : PopulationLossOn H μ loss G) (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (hn : 0 < n) (hη : 0 < η) (hG : 0 ≤ G) (hclosed : IsClosed H) (hconv : Convex ℝ H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    (hD : Metric.infDist (x₀ : E) (riskMinimizers H μ loss) ≤ D) :
    (∫ ω, excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E))) ∂P) ≤
      D^2 / (2*n*η) + η*G^2/2 := by
  obtain ⟨u, hu, hd⟩ := p.exists_minimizer_dist_le hG hclosed hatt hD
  let v : H := ⟨u, hu.1⟩
  have hmin : IsMinOn (populationRisk μ loss) H u := by
    apply isMinOn_iff.mpr
    intro x hx
    have hv : populationRisk μ loss u = optimalRisk H μ loss := hu.2
    rw [hv]
    exact sub_nonneg.mp (excessRisk_nonneg hx hatt)
  have hdist : ∀ᵐ ω ∂P, ‖(W 0 ω : E) - (v : E)‖ ≤ D := by
    filter_upwards [run.initial] with ω he
    rw [he]
    exact hd
  let m (i : Fin n) : MeasurableSpace Ω := mZ.comap (z i.val)
  have hle (i : Fin n) : m i ≤ mΩ := measurable_iff_comap_le.mp (run.observed i)
  have hhist (i : ℕ) := sampleHistory_le run.seed_le hle i
  have hmW (i : ℕ) (hi : i < n) : Measurable (W i) :=
    (run.adapted i hi.le).mono (hhist i) le_rfl
  have hinc (i : Fin n) := run.observed_increment p hη.le hG v hmin hd i
  apply p.expected_average_le_of_replacement hG hconv hn hη W z hmW v hmin hdist run.steps
    (fun i hi ↦ (hinc ⟨i,hi⟩).1)
  · intro i hi
    exact integrable_condExp.congr (hinc ⟨i,hi⟩).2
  · intro i hi
    exact (integral_congr_ae (hinc ⟨i,hi⟩).2.symm).trans (integral_condExp (hhist i))

/-- The exact, unit-constant tuned expectation bound (paragraph following avg). -/
theorem PopulationLossOn.expected_average_tuned
    (p : PopulationLossOn H μ loss G)
    (run : FiniteSampleRun P μ H loss (D / (G * Real.sqrt n)) G n x₀ seed W z)
    (hn : 0 < n) (hDpos : 0 < D) (hG : 0 < G) (hclosed : IsClosed H) (hconv : Convex ℝ H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    (hD : Metric.infDist (x₀ : E) (riskMinimizers H μ loss) ≤ D) :
    (∫ ω, excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E))) ∂P) ≤
      D*G / Real.sqrt n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs := Real.sqrt_pos.2 hn'
  apply (p.expected_average_le run hn (div_pos hDpos (mul_pos hG hs)) hG.le hclosed hconv hatt hD).trans_eq
  field_simp [hn'.ne', hG.ne', hs.ne', hDpos.ne']
  nlinarith only [Real.sq_sqrt hn'.le]

end LastIterate
