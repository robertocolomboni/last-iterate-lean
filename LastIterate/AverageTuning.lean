module
public import LastIterate.AveragePAC

/-! Prescribed-confidence tuning, including the extreme-confidence branch.
This does not assert that a single confidence-independent step gives this
bound on an unbounded domain. -/

public section
namespace LastIterate
open MeasureTheory Real

variable {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η G D : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [BorelSpace E] [IsProbabilityMeasure P] in
theorem PopulationLossOn.average_cap (p : PopulationLossOn H μ loss G)
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) (hn : 0 < n)
    (hη : 0 ≤ η) (hG : 0 ≤ G) (hclosed : IsClosed H) (hconv : Convex ℝ H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    (hD : Metric.infDist (x₀:E) (riskMinimizers H μ loss) ≤ D) :
    ∀ᵐ ω ∂P, excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E))) ≤
      D*G+n*η*G^2 := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  filter_upwards [run.steps, run.initial] with ω hs hinit
  apply (p.excessRisk_iterateAverage_le hconv hn (fun i _ ↦ (W i ω).property)).trans
  apply (div_le_iff₀ hn').mpr
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (D*G+n*η*G^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := (Finset.mem_range.mp hi).le
      have hi' := hs.population_excess_cap (D := D) p hη hG (fun j _ ↦ (W j ω).property) hclosed hatt
        (by rwa [hinit]) hin
      exact hi'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hin) hη) (sq_nonneg G)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem PopulationLossOn.average_pac_tuned (p : PopulationLossOn H μ loss G)
    {δ : ℝ} (run : FiniteSampleRun P μ H loss (D/(G*sqrt (n*log (exp 1/δ)))) G n x₀ seed W z)
    (hn : 0 < n) (hDpos : 0 < D) (hG : 0 < G) (hclosed : IsClosed H) (hconv : Convex ℝ H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    (hD : Metric.infDist (x₀:E) (riskMinimizers H μ loss) ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1-δ ≤ P.real {ω | excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E))) ≤
      36*D*G*min 1 (sqrt (log (exp 1/δ)/n))} := by
  let L := log (exp 1/δ)
  let η := D/(G*sqrt (n*L))
  have hL : 0 < L := by
    dsimp [L]; rw [log_div (exp_pos _).ne' hδ.ne', log_exp]
    linarith only [log_nonpos hδ.le hδ1]
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hnS := sqrt_pos.mpr hN
  have hLS := sqrt_pos.mpr hL
  have heta : 0 < η := by dsimp only [η]; positivity
  change 1-δ ≤ P.real {ω | excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω:E))) ≤
    36*D*G*min 1 (sqrt (L/n))}
  by_cases h : L ≤ n
  · have hroot : sqrt (L/n) ≤ 1 := by
      rw [← sqrt_one]; apply sqrt_le_sqrt; exact (div_le_one hN).mpr h
    rw [min_eq_right hroot]
    have he : 18*(D^2/(n*η)+η*G^2*L) = 36*D*G*sqrt (L/n) := by
      dsimp only [η]; rw [sqrt_mul hN.le, sqrt_div hL.le]
      field_simp
      nlinarith only [sq_sqrt hN.le, sq_sqrt hL.le]
    rw [← he]
    exact p.average_pac run hn heta hG hclosed hconv hatt hD hδ hδ1
  · have hroot : 1 ≤ sqrt (L/n) := by
      rw [← sqrt_one]; apply sqrt_le_sqrt; exact (one_le_div hN).mpr (le_of_not_ge h)
    rw [min_eq_left hroot]
    have hd : n*η*G^2 ≤ D*G := by
      dsimp only [η]; rw [sqrt_mul hN.le]
      have hr := sqrt_le_sqrt (le_of_not_ge h)
      field_simp
      nlinarith only [sq_sqrt hN.le, mul_le_mul_of_nonneg_left hr hnS.le,
        mul_nonneg (mul_nonneg hDpos.le (sq_nonneg G)) (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hr hnS.le))]
    have hall := (p.average_cap run hn heta.le hG.le hclosed hconv hatt hD).mono
      (fun ω hh ↦ hh.trans (show D*G+n*η*G^2 ≤ 36*D*G*1 by nlinarith only [hd, mul_nonneg hDpos.le hG.le]))
    have hmeas := measure_congr (ae_eq_univ.mpr hall)
    rw [Measure.real, hmeas, measure_univ, ENNReal.toReal_one]
    linarith only [hδ]

end LastIterate
