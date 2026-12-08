module

public import LastIterate.ExcursionData
public import LastIterate.ProxExistence
import Mathlib.Tactic.Linarith

/-! The moving predictable comparator in `orbit:tracking`. -/

public section
namespace LastIterate
open Set MeasureTheory ProbabilityTheory

variable {E Z Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E} {μ : Measure Z}
    [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {G η : ℝ}

section Prox
variable [ProperSpace E] {F : E → ℝ}

/-- Exact iterated resolvent restricted to its feasible input and output. -/
@[expose] noncomputable def ProxObjective.feasibleOrbit (h : ProxObjective H F) (hη : 0 < η)
    (i : ℕ) (x : H) : H :=
  ⟨h.orbit η hη x i, (h.orbit_run hη x.2 i).feasible i le_rfl⟩

theorem ProxObjective.feasibleOrbit_measurable (h : ProxObjective H F) (hη : 0 < η) (i : ℕ) :
    Measurable (h.feasibleOrbit hη i) := by
  apply Measurable.subtype_mk
  have hl : LipschitzWith 1 (fun x : E ↦ h.orbit η hη x i) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h.orbit_contraction hη x y i
  exact hl.continuous.measurable.comp measurable_subtype_coe

omit [MeasurableSpace E] [BorelSpace E] in
/-- The canonical unconstrained-input resolvent moves a feasible input by
at most ηG; only the Lipschitz bound on H is used. -/
theorem ProxObjective.feasibleOrbit_step_le (h : ProxObjective H F) (hη : 0 < η) (hG : 0 ≤ G)
    (hL : ∀ x ∈ H, ∀ y ∈ H, |F x - F y| ≤ G * ‖x-y‖) (i : ℕ) (x : H) :
    ‖(h.feasibleOrbit hη (i+1) x:E) - h.feasibleOrbit hη i x‖ ≤ η*G := by
  let Q := h.orbit η hη x
  have hr := h.orbit_run hη x.2 (i+1)
  have hd := (div_le_iff₀ hη).mp (hr.decrement hη (Nat.lt_succ_self i))
  have hl := (le_abs_self _).trans (hL (Q i) (hr.feasible i (by omega))
    (Q (i+1)) (hr.feasible _ le_rfl))
  rw [norm_sub_rev (Q i) (Q (i+1))] at hl
  change ‖Q (i+1)-Q i‖ ≤ η*G
  by_contra! hbad
  by_cases hz : ‖Q (i+1)-Q i‖ = 0
  · exact hbad.not_ge (hz.trans_le (mul_nonneg hη.le hG))
  · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hlt := mul_lt_mul_of_pos_right hbad hpos
    have hle := mul_le_mul_of_nonneg_right hl hη.le
    change ‖Q (i+1) - Q i‖^2 ≤ (F (Q i) - F (Q (i+1))) * η at hd
    linarith only [hle, hlt, hd]

end Prox

variable {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The two query points can both depend measurably on the old observations.
A deterministic a.s. bound on their separation guarantees integrability
without bounded individual losses. -/
theorem PopulationLossOn.predictable_comparison_centered (p : PopulationLossOn H μ loss G)
    (hG : 0 ≤ G) (hm : m ≤ mΩ) (W U : Ω → H) (hW : Measurable[m] W) (hU : Measurable[m] U)
    {S : Ω → Z} (hS : Measurable S) (hi : Indep m (MeasurableSpace.comap S inferInstance) P)
    (hlaw : P.map S = μ) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖(W ω:E)-U ω‖ ≤ M) :
    let B := fun ω ↦ loss (W ω) (S ω) - loss (U ω) (S ω)
    let D := fun ω ↦ populationRisk μ loss (W ω) - populationRisk μ loss (U ω)
    Integrable (D-B) P ∧ P[D-B | m] =ᵐ[P] 0 := by
  intro B D
  have hW' := hW.mono hm le_rfl
  have hU' := hU.mono hm le_rfl
  have hB : Integrable B P := by
    apply (integrable_const (G*M)).mono'
      ((p.joint_measurable.comp (hW'.prodMk hS)).sub
        (p.joint_measurable.comp (hU'.prodMk hS))).aestronglyMeasurable
    exact hM.mono fun ω hh ↦ (p.sample_lipschitz _ (W ω).2 _ (U ω).2 _).trans
      (mul_le_mul_of_nonneg_left hh hG)
  let f : Ω × Z → ℝ := fun q ↦ loss (W q.1) q.2 - loss (U q.1) q.2
  have hf : Measurable[m.prod inferInstance] f :=
    (p.joint_measurable.comp ((hW.comp measurable_fst).prodMk measurable_snd)).sub
      (p.joint_measurable.comp ((hU.comp measurable_fst).prodMk measurable_snd))
  have he : P[B | m] =ᵐ[P] D := (condExp_fresh_sample hm hS hi hlaw hf hB).trans
    (Filter.Eventually.of_forall fun ω ↦ integral_sub (p.integrable (W ω).2) (p.integrable (U ω).2))
  have hDi : Integrable D P := integrable_condExp.congr he
  have hRm : Measurable (fun v : H ↦ populationRisk μ loss v) :=
    (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith hG).continuousOn).measurable
  have hDm : Measurable[m] D := (hRm.comp hW).sub (hRm.comp hU)
  have hId := condExp_of_stronglyMeasurable hm hDm.stronglyMeasurable hDi
  refine ⟨hDi.sub hB, (condExp_sub hDi hB m).trans ?_⟩
  filter_upwards [he] with ω hω
  simp [hId, hω]

omit [MeasurableSpace E] [BorelSpace E] in
/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
theorem tracking_compare_step {F f : E → ℝ} {H : Set E} {w w' q q' : E}
    (hη : 0 < η) (hw : w ∈ H) (hc : ConvexOn ℝ H F) (hq : IsExactProx H F η q q')
    (hstep : 2*η*(f w-f q') ≤ ‖w-q'‖^2-‖w'-q'‖^2+η^2) :
    ‖w'-q'‖^2 ≤ ‖w-q‖^2+η^2+2*η*(F w-F q'-(f w-f q')) := by
  have hh := proximal_three_point hη hq.1 hw hc hq.2
  rw [norm_sub_rev q w, norm_sub_rev q' w] at hh
  linarith only [hstep, hh, sq_nonneg ‖q'-q‖]

end LastIterate
