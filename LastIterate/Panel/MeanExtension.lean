module
public import LastIterate.Panel.Directional
public import LastIterate.Panel.WeakCompact
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The extension of the mean used at a deterministic anchor is the
integral of the individual extensions. It need not be the infimal
Lipschitz extension of the mean. -/
public section
namespace LastIterate.Panel
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E} [CompactSpace H]
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ}

@[expose] noncomputable def meanExtension (p : PopulationLossOn H μ loss 1) (ref : H) (y : E) : ℝ :=
  populationRisk μ loss ref + ∫ f, extendUnit H f.val y ∂sampleParameterLaw p ref

omit [ProperSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem extendedSample_continuous (p : PopulationLossOn H μ loss 1) (ref : H) (y : E) :
    Continuous (fun f : sampleSpace p ref ↦ extendUnit H f.val y) :=
  (parameterExtension_continuous p ref).comp (continuous_const.prodMk continuous_id)

omit [BorelSpace E] in
theorem extendedSample_integrable (p : PopulationLossOn H μ loss 1) (ref : H) (y : E) :
    Integrable (fun f ↦ extendUnit H f.val y) (sampleParameterLaw p ref) := by
  let _ : Nonempty H := ⟨ref⟩
  apply (integrable_const (dist y (ref:E))).mono' (extendedSample_continuous p ref y).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro f
  have hf := sampleSpace_properties p ref f
  have hd := (extend_lipschitz hf.2).dist_le_mul y ref
  simpa only [extend_agrees hf.2, hf.1, dist_zero_right, NNReal.coe_one, one_mul] using hd

omit [BorelSpace E] in
theorem meanExtension_agrees (p : PopulationLossOn H μ loss 1) (ref x : H) :
    meanExtension p ref x = populationRisk μ loss x := by
  have h := (sampleParameter_hasLaw p ref).integral_comp (extendedSample_continuous p ref x).aestronglyMeasurable
  rw [meanExtension,← h]
  simp only [extend_agrees (sampleSpace_properties p ref _).2]
  change populationRisk μ loss ref + (∫ z, loss x z - loss ref z ∂μ) = populationRisk μ loss x
  rw [integral_sub (p.integrable x.2) (p.integrable ref.2),populationRisk,populationRisk]
  ring

omit [BorelSpace E] in
theorem testQuot_mean (p : PopulationLossOn H μ loss 1) (ref : H) (a v : E) (i : ℕ) :
    testQuot (meanExtension p ref) a v i =
      ∫ f, testQuot (extendUnit H f.val) a v i ∂sampleParameterLaw p ref := by
  simp only [testQuot,meanExtension,add_sub_add_left_eq_sub,integral_div]
  rw [integral_sub (extendedSample_integrable p ref _) (extendedSample_integrable p ref _)]

/-- Dominated convergence for the full pushed-forward law: a maximizing
selection of slopes gives the directional derivative of the true extended mean. -/
theorem exists_test_mean (p : PopulationLossOn H μ loss 1) (ref : H) (hH : Convex ℝ H) (a v : E) :
    ∃ g : sampleSpace p ref → E, Measurable g ∧
      (∀ f, ‖g f‖ ≤ 1 ∧ RelativeSupport univ (extendUnit H f.val) a (g f)) ∧
      Tendsto (testQuot (meanExtension p ref) a v) atTop (𝓝 ⟪∫ f, g f ∂sampleParameterLaw p ref,v⟫) := by
  let _ : Nonempty H := ⟨ref⟩
  obtain ⟨g,hm,hg⟩ := exists_measurable_directional_support p ref hH a v
  refine ⟨g,hm,fun f ↦ ⟨(hg f).1,(hg f).2.1⟩,?_⟩
  let ν := sampleParameterLaw p ref
  have hi : Integrable g ν := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall (fun f ↦ (hg f).1))
  have hq (i : ℕ) : Continuous (fun f : sampleSpace p ref ↦ testQuot (extendUnit H f.val) a v i) :=
    ((extendedSample_continuous p ref _).sub (extendedSample_continuous p ref _)).div_const _
  have hh := tendsto_integral_of_dominated_convergence (μ:=ν) (fun _ ↦ ‖v‖)
    (fun i ↦ (hq i).aestronglyMeasurable) (integrable_const _)
    (fun i ↦ .of_forall (fun f ↦ testQuot_bound (extend_lipschitz (sampleSpace_properties p ref f).2) a v i))
    (.of_forall (fun f ↦ testQuot_tendsto (sampleSpace_extension_convex p ref hH f)
      (extend_lipschitz (sampleSpace_properties p ref f).2) v (hg f).2.1 (hg f).2.2))
  change Tendsto (fun i ↦ ∫ f, testQuot (extendUnit H f.val) a v i ∂ν) atTop
    (𝓝 (∫ f, ⟪g f,v⟫ ∂ν)) at hh
  have he : (∫ f, ⟪g f,v⟫ ∂ν) = ⟪∫ f, g f ∂ν,v⟫ := by
    calc _ = ∫ f, ⟪v,g f⟫ ∂ν := integral_congr_ae (.of_forall (fun _ ↦ real_inner_comm _ _))
         _ = ⟪v, ∫ f, g f ∂ν⟫ := integral_inner hi v
         _ = _ := real_inner_comm _ _
  rw [he] at hh
  rwa [← funext (testQuot_mean p ref a v)] at hh

end LastIterate.Panel
