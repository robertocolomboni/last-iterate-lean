module
public import LastIterate.Refined.ConfiguredRate
/-! The uniform refined expectation, its return to original units, and
the manuscript's main theorem. Every input about the stochastic process
has been proved from the finite iid sample/one-step assumptions. -/
@[expose] public section
namespace LastIterate
open Normalization LastIterate.Localization Refined
universe u v
theorem refined_expectation : ∃ K : ℝ,0<K ∧ NormalizedMeanRate.{u,v} dimPenalty K :=
  normalized_mean_of_config configured_rate
theorem bounded_expected : ∃ K : ℝ,0<K ∧ BoundedExpected.{u,v} K := by
  obtain ⟨K,hK,he⟩ := refined_expectation.{u,v}
  exact ⟨K,hK,fun r p hη hG hB hH hc hdiam hd hn ↦
    mean_to_original he r p hη hG hB hH hc hdiam hd hn⟩
theorem last_iterate_expected : ∃ K : ℝ,0<K ∧ InitialExpected.{u,v} K := by
  obtain ⟨K,hK,he⟩ := bounded_expected.{u,v}
  exact last_iterate_expected_of_bounded hK he
theorem last_iterate : ∃ K : ℝ,0<K ∧ InitialExpected.{u,v} K ∧ InitialConfidence.{u,v} K := by
  obtain ⟨K,hK,he⟩ := last_iterate_expected.{u,v}
  exact main_of_expected hK he
end LastIterate
