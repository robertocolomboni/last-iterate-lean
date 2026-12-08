module

public import LastIterate.PopulationRisk
public import LastIterate.Trajectory
import Mathlib.Analysis.Convex.Jensen

/-!
# The expectation part of Proposition `avg`

The average uses the old iterates `W 0,…,W (n-1)`. A pathwise observed-loss
bound does not by itself control the population loss. The assembly lemma
therefore explicitly distinguishes the actual population excess and the observed
loss increment and identifies exactly which fresh-sample integral equality is used.
-/

public section

namespace LastIterate

open MeasureTheory Set
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Set E} {n : ℕ}

/-- The average in `avg`: the last summand is the iterate just *before* the
final update. -/
noncomputable def iterateAverage (n : ℕ) (w : ℕ → E) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, w i

theorem iterateAverage_mem (hH : Convex ℝ H) (hn : 0 < n) {w : ℕ → E}
    (hw : ∀ i < n, w i ∈ H) : iterateAverage n w ∈ H := by
  have h := hH.centerMass_mem (t := Finset.range n) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (by simpa using hn) (fun i hi ↦ hw i (Finset.mem_range.mp hi))
  simpa [iterateAverage, Finset.centerMass] using h

/-- Finite uniform-weight Jensen at the old iterates. -/
theorem iterateAverage_jensen {F : E → ℝ} (hF : ConvexOn ℝ H F) (hn : 0 < n)
    {w : ℕ → E} (hw : ∀ i < n, w i ∈ H) :
    F (iterateAverage n w) ≤ (∑ i ∈ Finset.range n, F (w i)) / n := by
  have h := hF.map_centerMass_le (t := Finset.range n) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (by simpa using hn) (fun i hi ↦ hw i (Finset.mem_range.mp hi))
  simpa [iterateAverage, Finset.centerMass, Function.comp_def, div_eq_inv_mul] using h

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace E]
    {μ : Measure Z} {P : Measure Ω} {G η D : ℝ} {loss : E → Z → ℝ}

theorem PopulationLossOn.excessRisk_iterateAverage_le [IsFiniteMeasure μ]
    (p : PopulationLossOn H μ loss G) (hH : Convex ℝ H) (hn : 0 < n)
    {w : ℕ → E} (hw : ∀ i < n, w i ∈ H) :
    excessRisk H μ loss (iterateAverage n w) ≤
      (∑ i ∈ Finset.range n, excessRisk H μ loss (w i)) / n := by
  have hconv : ConvexOn ℝ H (excessRisk H μ loss) := by
    change ConvexOn ℝ H (fun x ↦ populationRisk μ loss x - optimalRisk H μ loss)
    simpa only [sub_eq_add_neg, Pi.add_def] using
      (p.convexOn hH).add_const (-optimalRisk H μ loss)
  exact iterateAverage_jensen hconv hn hw

variable [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ]

/-- The actual averaged excess is integrable: it is measurable, nonnegative,
and dominated by the integrable average of the individual population excesses. -/
theorem PopulationLossOn.integrable_excessRisk_iterateAverage (p : PopulationLossOn H μ loss G)
    (hG : 0 ≤ G) (hH : Convex ℝ H) (hn : 0 < n)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    (W : ℕ → Ω → H) (hW : ∀ i < n, Measurable (W i))
    (hi : ∀ i < n, Integrable (fun ω ↦ excessRisk H μ loss (W i ω)) P) :
    Integrable (fun ω ↦ excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E)))) P := by
  let A (ω : Ω) := iterateAverage n (fun i ↦ (W i ω : E))
  have hA (ω : Ω) : A ω ∈ H := iterateAverage_mem hH hn (fun i _ ↦ (W i ω).2)
  have hmA : Measurable A := ((Finset.range n).measurable_fun_sum
    (fun i hi ↦ measurable_subtype_coe.comp (hW i (Finset.mem_range.mp hi)))).const_smul (n : ℝ)⁻¹
  have hmR : Measurable (fun v : H ↦ populationRisk μ loss v) :=
    (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith hG).continuousOn).measurable
  have hm : Measurable (fun ω ↦ excessRisk H μ loss (A ω)) :=
    (hmR.comp (hmA.subtype_mk (h := hA))).sub measurable_const
  have him := (integrable_finsetSum (Finset.range n) (fun i hi' ↦ hi i (Finset.mem_range.mp hi'))).div_const (n : ℝ)
  apply him.mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (excessRisk_nonneg (hA ω) hatt)]
  exact p.excessRisk_iterateAverage_le hH hn (fun i _ ↦ (W i ω).2)

/-- Expectation assembly in the proof of `avg` (not the PAC statement).
`hrepl` is the fresh-sample expectation identity for each individual
increment, not a claim about the average. Integrability premises for these
increments can be supplied by localization and conditioning. -/
theorem PopulationLossOn.expected_average_le_of_replacement [IsProbabilityMeasure P]
    (p : PopulationLossOn H μ loss G) (hG : 0 ≤ G) (hH : Convex ℝ H)
    (hn : 0 < n) (hη : 0 < η) (W : ℕ → Ω → H) (z : ℕ → Ω → Z)
    (hW : ∀ i < n, Measurable (W i)) (u : H) (hmin : IsMinOn (populationRisk μ loss) H u)
    (hD : ∀ᵐ ω ∂P, ‖(W 0 ω : E) - (u : E)‖ ≤ D)
    (hstep : ∀ᵐ ω ∂P, HasSteps H (fun i ↦ (W i ω : E)) (fun i v ↦ loss v (z i ω)) η G n)
    (hB : ∀ i < n, Integrable (fun ω ↦ loss (W i ω) (z i ω) - loss u (z i ω)) P)
    (hR : ∀ i < n, Integrable (fun ω ↦ excessRisk H μ loss (W i ω)) P)
    (hrepl : ∀ i < n, (∫ ω, excessRisk H μ loss (W i ω) ∂P) =
      ∫ ω, loss (W i ω) (z i ω) - loss u (z i ω) ∂P) :
    (∫ ω, excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E))) ∂P) ≤
      D ^ 2 / (2 * n * η) + η * G ^ 2 / 2 := by
  let B (i : ℕ) (ω : Ω) := loss (W i ω) (z i ω) - loss u (z i ω)
  let R (i : ℕ) (ω : Ω) := excessRisk H μ loss (W i ω)
  have hiR (i : ℕ) (hi : i ∈ Finset.range n) : Integrable (R i) P := hR i (Finset.mem_range.mp hi)
  have hiB (i : ℕ) (hi : i ∈ Finset.range n) : Integrable (B i) P := hB i (Finset.mem_range.mp hi)
  have hiA := p.integrable_excessRisk_iterateAverage hG hH hn ⟨u, u.2, hmin⟩ W hW hR
  calc
    _ ≤ ∫ ω, (∑ i ∈ Finset.range n, R i ω) / n ∂P :=
      integral_mono hiA ((integrable_finsetSum _ hiR).div_const _) (fun ω ↦
        p.excessRisk_iterateAverage_le hH hn (fun i _ ↦ (W i ω).2))
    _ = ∫ ω, (∑ i ∈ Finset.range n, B i ω) / n ∂P := by
      rw [integral_div, integral_div, integral_finsetSum _ hiR, integral_finsetSum _ hiB]
      exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl (fun i hi ↦ hrepl i (Finset.mem_range.mp hi)))
    _ ≤ ∫ _ω : Ω, D ^ 2 / (2 * n * η) + η * G ^ 2 / 2 ∂P := by
      apply integral_mono_ae ((integrable_finsetSum _ hiB).div_const _) (integrable_const _)
      filter_upwards [hstep, hD] with ω hs hd
      exact hs.average_observed u.2 hη hn hd
    _ = _ := by simp

end LastIterate
