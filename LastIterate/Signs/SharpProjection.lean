module

public import LastIterate.Signs.SharpCLT
public import LastIterate.Signs.SharpBall
public import LastIterate.Signs.DateSamples
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Rotational invariance and the independent random unit direction -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace BigOperators Topology ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℕ} {X : ℕ → Ω → RowVector q}

/-- The increment's fixed unit projection satisfies all hypotheses of the
scalar CLT; the support bound and positive variance were proved for the
actual uniform ball rather than specified as sampling assumptions. -/
theorem uniformUnitBall_prefix_projection_escape (hI : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformUnitBall q) P) {e : RowVector q} (he : ‖e‖=1) :
    Tendsto (fun n ↦ P.real {ω | 1 < |⟪e,prefixValue X n ω⟫|}) atTop (𝓝 1) := by
  let J := innerSL ℝ e
  let Y (i : ℕ) := J ∘ X i
  have hYi : iIndepFun Y P := hI.comp (fun _ ↦ J) (fun _ ↦ J.continuous.measurable)
  have hl (i : ℕ) : IdentDistrib (Y i) J P (uniformUnitBall q) :=
    ((hX i).identDistrib HasLaw.id).comp J.continuous.measurable
  have h := iid_sum_abs_gt_one_tendsto hYi (fun i ↦ (hl i).trans (hl 0).symm)
    ((hl 0).memLp_iff.mpr (uniformUnitBall_projection_memLp he 2))
    ((hl 0).integral_eq.trans (uniformUnitBall_projection_centered e))
    ((hl 0).variance_eq ▸ uniformUnitBall_projection_variance_pos he)
  simpa only [Y,J,Function.comp_apply,innerSL_apply_apply,prefixValue,inner_sum] using h

omit [IsProbabilityMeasure P] in
/-- For the finite iid prefix, every unit direction has the same score law.
Apply one orthogonal reflection to each coordinate of the product law. -/
theorem uniformUnitBall_prefix_projection_identDistrib (hI : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformUnitBall q) P) (t : ℕ) {v e : RowVector q}
    (hve : ‖v‖=‖e‖) : IdentDistrib (fun ω ↦ ⟪v,prefixValue X t ω⟫) (fun ω ↦ ⟪e,prefixValue X t ω⟫) P P := by
  let L := (ℝ ∙ (v-e))ᗮ.reflection
  have hLv : L v = e := Submodule.reflection_sub hve
  let Z (ω : Ω) (i : Fin t) := X i ω
  let μ := fun _ : Fin t ↦ uniformUnitBall q
  have hZ : HasLaw Z (Measure.pi μ) P := (hI.precomp Fin.val_injective).hasLaw_pi (fun i ↦ hX i)
  have hLZ := (measurePreserving_pi μ μ (fun _ ↦ uniformUnitBall_measurePreserving L)).comp_hasLaw hZ
  let F (z : Fin t → RowVector q) := ⟪e,∑ i, z i⟫
  have hm : Measurable F := (innerSL ℝ e).continuous.measurable.comp (Finset.measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i))
  have hh := (hLZ.identDistrib hZ).comp hm
  have hs (ω : Ω) : ∑ i : Fin t, Z ω i = prefixValue X t ω := Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) t
  have hl (ω : Ω) : ⟪e,∑ i : Fin t, L (Z ω i)⟫ = ⟪v,prefixValue X t ω⟫ := by
    rw [← map_sum,← hLv,L.inner_map_map,hs]
  simpa only [Function.comp_apply,Function.comp_def,F,hl,hs] using hh

/-- Independence lets us average the fixed-direction identity against the
law of a random unit vector; the resulting tail is exactly the same, not
merely bounded below. -/
theorem independent_unit_prefix_projection_tail (hI : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformUnitBall q) P) (t : ℕ) {U : Ω → RowVector q}
    (hm : AEMeasurable U P) (hu : ∀ ω, ‖U ω‖ = 1) (hU : IndepFun U (prefixValue X t) P)
    {e : RowVector q} (he : ‖e‖=1) :
    P {ω | 1 < |⟪U ω,prefixValue X t ω⟫|} = P {ω | 1 < |⟪e,prefixValue X t ω⟫|} := by
  let S := prefixValue X t
  have hmS : AEMeasurable S P := Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hX i).aemeasurable)
  let ν := P.map U
  let ξ := P.map S
  have hν : HasLaw U ν P := ⟨hm,rfl⟩
  have hξ : HasLaw S ξ P := ⟨hmS,rfl⟩
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure_iff.mp inferInstance
  let : IsProbabilityMeasure ξ := hξ.isProbabilityMeasure_iff.mp inferInstance
  let A := {z : RowVector q × RowVector q | 1 < |⟪z.1,z.2⟫|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_fst.inner (𝕜 := ℝ) measurable_snd))
  have hunit : ∀ᵐ u ∂ν, ‖u‖=1 := (hν.ae_iff (by fun_prop)).mp (.of_forall hu)
  change P {ω | (U ω,S ω) ∈ A} = P {ω | 1 < |⟪e,S ω⟫|}
  calc
    _ = ν.prod ξ A := (hU.hasLaw_prod hν hξ).measure_eq (p := (· ∈ A)) hA
    _ = _ := ?_
  rw [Measure.prod_apply hA]
  have hs : ∀ᵐ u ∂ν, ξ (Prod.mk u ⁻¹' A) = P {ω | 1 < |⟪e,S ω⟫|} := by
    filter_upwards [hunit] with u hu1
    refine ((hξ.measure_eq (p := (· ∈ Prod.mk u ⁻¹' A)) (measurable_prodMk_left hA)).symm).trans ?_
    exact (uniformUnitBall_prefix_projection_identDistrib hI hX t (hu1.trans he.symm)).measure_mem_eq
      (s := {a : ℝ | 1 < |a|}) (measurableSet_lt measurable_const continuous_abs.measurable)
  rw [lintegral_congr_ae hs,lintegral_const,measure_univ,mul_one]

end LastIterate.Signs
