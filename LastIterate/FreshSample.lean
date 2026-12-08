module

public import LastIterate.PopulationRisk
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fresh observations and the conditional population risk

This argument uses the product law of independent measurable maps, Fubini
on rectangles, and the history-event characterization of conditional expectation.
No regular conditional law or standard-Borel assumption on observations is needed.
-/

public section

namespace LastIterate

open Set MeasureTheory ProbabilityTheory

variable {Ω A Z : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]
    [mZ : MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Given the value of T, average the second argument of an integrable
jointly measurable function against the marginal law of an independent S. -/
theorem condExp_independent_pair {T : Ω → A} {S : Ω → Z}
    (hT : Measurable T) (hS : Measurable S) (hi : IndepFun T S P)
    {F : A × Z → ℝ} (hF : Measurable F) (hint : Integrable (fun ω ↦ F (T ω, S ω)) P) :
    P[fun ω ↦ F (T ω, S ω) | mA.comap T] =ᵐ[P] fun ω ↦ ∫ z, F (T ω, z) ∂P.map S := by
  have hpair := hT.prodMk hS
  have hlaw := hi.map_prod_eq_prod_map_map hT.aemeasurable hS.aemeasurable
  have hprod : Integrable F ((P.map T).prod (P.map S)) := by
    rw [← hlaw]
    exact (integrable_map_measure hF.aestronglyMeasurable hpair.aemeasurable).2 hint
  let g : A → ℝ := fun a ↦ ∫ z, F (a, z) ∂P.map S
  have hgm : StronglyMeasurable g := hF.stronglyMeasurable.integral_prod_right'
  have hgi : Integrable (g ∘ T) P := hprod.integral_prod_left.comp_measurable hT
  have hTh : Measurable[mA.comap T] T := measurable_iff_comap_le.mpr le_rfl
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hT.comap_le hint
    (fun _ _ _ ↦ hgi.integrableOn) ?_ ((hgm.comp_measurable hTh).aestronglyMeasurable)
  intro s hs _
  obtain ⟨t, ht, rfl⟩ := hs
  calc ∫ ω in T ⁻¹' t, g (T ω) ∂P = ∫ a in t, g a ∂P.map T :=
         (setIntegral_map ht hgm.aestronglyMeasurable hT.aemeasurable).symm
       _ = ∫ p in t ×ˢ (univ : Set Z), F p ∂(P.map T).prod (P.map S) := by
         simpa [g] using (setIntegral_prod F (s := t) (t := (univ : Set Z))
           hprod.integrableOn).symm
       _ = ∫ ω in T ⁻¹' t, F (T ω, S ω) ∂P := by
         rw [← hlaw]
         have he : (fun ω ↦ (T ω, S ω)) ⁻¹' (t ×ˢ (univ : Set Z)) = T ⁻¹' t := by
           ext ω
           simp
         rw [← he]
         exact setIntegral_map (ht.prod MeasurableSet.univ) hF.aestronglyMeasurable hpair.aemeasurable

/-- Conditioning on an arbitrary history σ-algebra. The history is used as
the first coordinate of a product law; it need not be countably generated. -/
theorem condExp_fresh_sample (hm : m ≤ mΩ)
    {S : Ω → Z} (hS : Measurable S) (hi : Indep m (mZ.comap S) P)
    {μ : Measure Z} (hlaw : P.map S = μ)
    {F : Ω × Z → ℝ} (hF : Measurable[m.prod mZ] F)
    (hint : Integrable (fun ω ↦ F (ω, S ω)) P) :
    P[fun ω ↦ F (ω, S ω) | m] =ᵐ[P] fun ω ↦ ∫ z, F (ω, z) ∂μ := by
  have hT : @Measurable Ω Ω mΩ m id := measurable_iff_comap_le.mpr (by simpa using hm)
  have hi' : @IndepFun Ω Ω Z mΩ m mZ id S P :=
    (IndepFun_iff_Indep (mβ := m) id S P).mpr (by simpa using hi)
  simpa only [MeasurableSpace.comap_id, id_eq, hlaw] using
    (condExp_independent_pair (mA := m) hT hS hi' hF hint)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {H : Set E} {loss : E → Z → ℝ} {G : ℝ}

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.


 -/
theorem PopulationLossOn.condExp_loss_sub_eq_excessRisk {μ : Measure Z} [IsProbabilityMeasure μ]
    (p : PopulationLossOn H μ loss G) (hm : m ≤ mΩ)
    {S : Ω → Z} (hS : Measurable S) (hi : Indep m (mZ.comap S) P) (hlaw : P.map S = μ)
    (W : Ω → H) (hW : Measurable[m] W) (u : H) (hmin : IsMinOn (populationRisk μ loss) H u)
    (hint : Integrable (fun ω ↦ loss (W ω) (S ω) - loss u (S ω)) P) :
    P[fun ω ↦ loss (W ω) (S ω) - loss u (S ω) | m] =ᵐ[P]
      fun ω ↦ excessRisk H μ loss (W ω) := by
  let F : Ω × Z → ℝ := fun q ↦ loss (W q.1) q.2 - loss u q.2
  have hF : Measurable[m.prod mZ] F := by
    exact (p.joint_measurable.comp ((hW.comp measurable_fst).prodMk measurable_snd)).sub
      (p.joint_measurable.comp (measurable_const.prodMk measurable_snd))
  apply (condExp_fresh_sample hm hS hi hlaw hF hint).trans
  exact Filter.Eventually.of_forall (fun ω ↦ by
    change (∫ z, loss (W ω) z - loss u z ∂μ) = _
    rw [integral_sub (p.integrable (W ω).2) (p.integrable u.2)]
    change populationRisk μ loss (W ω) - populationRisk μ loss u =
      populationRisk μ loss (W ω) - optimalRisk H μ loss
    rw [optimalRisk_eq_of_min u.2 hmin])

/-- The expectation version used when one integrates a finite telescoping sum. -/
theorem PopulationLossOn.integral_excessRisk_eq_integral_loss_sub {μ : Measure Z}
    [IsProbabilityMeasure μ] (p : PopulationLossOn H μ loss G) (hm : m ≤ mΩ)
    {S : Ω → Z} (hS : Measurable S) (hi : Indep m (mZ.comap S) P) (hlaw : P.map S = μ)
    (W : Ω → H) (hW : Measurable[m] W) (u : H) (hmin : IsMinOn (populationRisk μ loss) H u)
    (hint : Integrable (fun ω ↦ loss (W ω) (S ω) - loss u (S ω)) P) :
    (∫ ω, excessRisk H μ loss (W ω) ∂P) = ∫ ω, loss (W ω) (S ω) - loss u (S ω) ∂P :=
  (integral_congr_ae (p.condExp_loss_sub_eq_excessRisk hm hS hi hlaw W hW u hmin hint).symm).trans
    (integral_condExp hm)

theorem PopulationLossOn.integrable_excessRisk_fresh {μ : Measure Z} [IsProbabilityMeasure μ]
    (p : PopulationLossOn H μ loss G) (hm : m ≤ mΩ)
    {S : Ω → Z} (hS : Measurable S) (hi : Indep m (mZ.comap S) P) (hlaw : P.map S = μ)
    (W : Ω → H) (hW : Measurable[m] W) (u : H) (hmin : IsMinOn (populationRisk μ loss) H u)
    (hint : Integrable (fun ω ↦ loss (W ω) (S ω) - loss u (S ω)) P) :
    Integrable (fun ω ↦ excessRisk H μ loss (W ω)) P :=
  integrable_condExp.congr (p.condExp_loss_sub_eq_excessRisk hm hS hi hlaw W hW u hmin hint)

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
theorem PopulationLossOn.integrable_loss_sub_of_dist_bound {μ : Measure Z}
    (p : PopulationLossOn H μ loss G) (hG : 0 ≤ G)
    {S : Ω → Z} (hS : Measurable S) (W : Ω → H) (hW : Measurable W) (u : H)
    {R : ℝ} (hR : ∀ᵐ ω ∂P, ‖(W ω : E) - u‖ ≤ R) :
    Integrable (fun ω ↦ loss (W ω) (S ω) - loss u (S ω)) P := by
  apply (integrable_const (G * R)).mono'
    ((p.joint_measurable.comp (hW.prodMk hS)).sub
      (p.joint_measurable.comp (measurable_const.prodMk hS))).aestronglyMeasurable
  filter_upwards [hR] with ω hω
  exact (p.sample_lipschitz _ (W ω).2 _ u.2 (S ω)).trans (mul_le_mul_of_nonneg_left hω hG)

end LastIterate
