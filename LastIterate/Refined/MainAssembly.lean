module
public import LastIterate.Refined.MeanAssembly
/-! Share one universal constant across BOTH clauses in the original
ambient units, on general closed convex H and the genuine distance to
the population minimizer set. This module states the proved implication
from the single-level recursion; it does not assume it as an axiom. -/
@[expose] public section
namespace LastIterate
open Set MeasureTheory Real Refinement LastIterate.Localization
universe u v
theorem initial_expected_mono {A B : ℝ} (hab : A≤B) (ha : InitialExpected.{u,v} A) :
    InitialExpected.{u,v} B := by
  intro Ω Z _ _ d n H μ _ loss P _ η G D seed W samples x₀ run p hη hG hH hc hm hD hd hn
  have hlog : 0≤log (exp 1*d) := by
    change 0≤refineLog d; exact zero_le_one.trans (refine_log hd).1
  exact (ha run p hη hG hH hc hm hD hd hn).trans (mul_le_mul_of_nonneg_right hab (by positivity))
theorem initial_confidence_mono {A B : ℝ} (hab : A≤B) (ha : InitialConfidence.{u,v} A) :
    InitialConfidence.{u,v} B := by
  intro Ω Z _ _ d n H μ _ loss P _ η G D seed W samples x₀ run p hη hG hH hc hm hD hd hn δ hδ hd' U
  have hbase : 1≤exp 1*(d:ℝ) := one_le_mul_of_one_le_of_one_le
    (one_le_exp (by norm_num)) (Nat.one_le_cast.mpr hd)
  have hlog := log_nonneg ((one_le_div hδ).mpr (hd'.le.trans hbase))
  let t := D^2/(n*η)+η*G^2*((d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ))
  have ht : 0≤t := by dsimp [t];positivity
  have hthreshold : A*t≤U := mul_le_mul_of_nonneg_right hab ht
  obtain ⟨h₁,h₂⟩ := ha run p hη hG hH hc hm hD hd hn δ hδ hd'
  let X := fun w ↦ excessRisk H μ loss (W n w)
  have s₁ : {w | U<X w}⊆{w | A*t<X w} := fun _ h ↦ lt_of_le_of_lt hthreshold h
  have s₂ : {w | X w≤A*t}⊆{w | X w≤U} := fun _ h ↦ le_trans h hthreshold
  exact ⟨(measureReal_mono s₁).trans h₁,h₂.trans (measureReal_mono s₂)⟩
theorem main_of_expected {A : ℝ} (hA : 0<A) (he : InitialExpected.{u,v} A) :
    ∃ K : ℝ,0<K ∧ InitialExpected.{u,v} K ∧ InitialConfidence.{u,v} K := by
  obtain ⟨B,_,hb⟩ := last_iterate_confidence.{u,v}
  exact ⟨max A B,hA.trans_le (le_max_left ..),initial_expected_mono (le_max_left ..) he,
    initial_confidence_mono (le_max_right ..) hb⟩
theorem main_of_normalized_mean {A : ℝ} (hA : 0<A) (hr : Normalization.NormalizedMeanRate.{u,v} dimPenalty A) :
    ∃ K : ℝ,0<K ∧ InitialExpected.{u,v} K ∧ InitialConfidence.{u,v} K := by
  obtain ⟨K,hK,he⟩ := last_iterate_expected_of_normalized hA hr
  exact main_of_expected hK he
end LastIterate
