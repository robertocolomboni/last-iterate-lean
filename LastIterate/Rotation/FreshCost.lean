module

public import LastIterate.Rotation.Replacement
public import LastIterate.Exact.Stability

/-! # Replacement transfers the observed loss to the genuine population risk -/
public section
namespace LastIterate.Rotation.SampleLoss
open Set Filter MeasureTheory
variable {Z : Type*} [MeasurableSpace Z] {H : Set ℝ} {μ : Measure Z} [IsProbabilityMeasure μ]
variable {loss : ℝ → Z → ℝ} {L : Z → ℝ} (l : SampleLoss H μ loss L) {η : ℝ} (hη : 0<η)

/-- At a fixed previous state perform two true updates with independent
fresh observations. The actual prior state is integrated out afterwards. -/
theorem fixed_replacement (v u : H) :
    (∫ z,(populationRisk μ loss (l.update η hη v z)-populationRisk μ loss u) -
      (loss (l.update η hη v z) z-loss u z) ∂μ) ≤ Real.sqrt 2*η*(∫ z,L z^2 ∂μ) := by
  let Y := l.update η hη v
  let G (q : Z × Z) := loss (Y q.2) q.1-loss u q.1
  let D (z : Z) := loss (Y z) z-loss u z
  let A (z : Z) := populationRisk μ loss (Y z)-populationRisk μ loss u
  have hY : Measurable Y := (l.update_measurable hη).comp (measurable_const.prodMk measurable_id)
  have hD : Integrable D μ := l.gap_integrable hY u measurable_id l.second (l.update_dist_L2 hη v u)
  have hG : Integrable G (μ.prod μ) := l.gap_integrable (hY.comp measurable_snd) u measurable_fst
    (l.second.comp_fst μ) ((l.update_dist_L2 hη v u).comp_snd μ)
  let F (q : Z × Z) := loss (Y q.1) q.2-loss u q.2
  have hF : Integrable F (μ.prod μ) := Measure.measurePreserving_swap.integrable_comp_of_integrable hG
  have hmF : Measurable F := (l.joint.comp ((hY.comp measurable_fst).prodMk measurable_snd)).sub
    (l.joint.comp (measurable_const.prodMk measurable_snd))
  have hav (z : Z) : A z=∫ s,F (z,s) ∂μ := (integral_sub (l.integrable_at (Y z)) (l.integrable_at u)).symm
  have hdiff : MemLp (fun q : Z × Z ↦ (Y q.2:ℝ)-Y q.1) 2 (μ.prod μ) := by
    let X z := (Y z:ℝ)-v
    have hx : MemLp X 2 μ := (l.second.const_mul η).mono'
      ((measurable_subtype_coe.comp hY).sub_const v.val).aestronglyMeasurable (.of_forall (l.update_move hη v))
    convert! (hx.comp_snd μ).sub (hx.comp_fst μ) using 1
    funext q
    dsimp [X]; ring
  change (∫ z,A z-D z ∂μ) ≤ _
  have hex := Exact.independent_copy_exchange Measure.measurePreserving_swap hF hmF hD
  change (∫ z,(∫ s,F (z,s) ∂μ)-D z ∂μ)=∫ q,G q-D q.1 ∂μ.prod μ at hex
  simp_rw [hav]
  rw [hex]
  apply (integral_mono (hG.sub (hD.comp_fst μ)) ((l.second.comp_fst μ).integrable_mul hdiff.norm) _).trans
    (l.fixed_copy_cost hη v)
  intro q
  change loss (Y q.2) q.1-loss u q.1-(loss (Y q.1) q.1-loss u q.1) ≤ L q.1*|(Y q.2:ℝ)-Y q.1|
  linarith only [(le_abs_self _).trans (l.gap_bound (Y q.2) (Y q.1) q.1)]

end LastIterate.Rotation.SampleLoss
