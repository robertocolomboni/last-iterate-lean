module
public import LastIterate.Lower.SharpFixed
import all LastIterate.Lower.WorstCase

/-! Independent fixed-dimensional cross-check: the L² estimate, before the
refined uniform-in-d estimate, already gives the right rate for fixed d.
This implication is not the main uniform-d expectation statement. -/
@[expose] public section
namespace LastIterate.WorstCase
open MeasureTheory Real
theorem fixed_mean_via_second {d : ℕ} (hd : 0<d) : ∃ C : ℝ,0<C ∧ FixedMean d C := by
  obtain ⟨C,hC,hs⟩ := last_iterate_second_moment.{0,0}
  refine ⟨C*(1+(d:ℝ)^2),by positivity,?_⟩
  intro D G η n hn A hD hG hη hA I
  have hr := finite_sample_run hA I; have hp := I.data
  rw [ambient_meas] at hr hp
  obtain ⟨hi,hb⟩ := hs hr hp hη hG I.convex I.closed I.attained I.within hd hn
  let X := perf (η:=η) A I
  let P := experiment (η:=η) A I
  have hL : MemLp X 2 P := (memLp_two_iff_integrable_sq (prob_measurable hA hG.le I).aestronglyMeasurable).mpr hi
  have hr' := le_sqrt_of_sq_le (Refinement.square_mean_le hL)
  change _ ≤ sqrt (∫ w,(X w)^2 ∂P) at hr'
  apply (hr'.trans hb).trans
  nlinarith only [mul_nonneg (mul_nonneg hC.le (sq_nonneg (d:ℝ))) (show 0≤D^2/(n*η) by positivity),
    mul_nonneg hC.le (show 0≤η*G^2 by positivity)]

theorem sharp_via_second {d : ℕ} (hd : 0<d) : ∃ C : ℝ,0<C ∧ FixedSharp d (1/40) C := by
  obtain ⟨_,_,h⟩ := fixed_mean_via_second hd
  exact sharp_fixed_of_mean hd h
end LastIterate.WorstCase
