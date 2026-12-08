module
public import LastIterate.Panel.NormalCone

/-! The mean plane at one deterministic anchor, on the original
observation space. A measurable representative is repaired on a
measurable null set, so the pointwise inequalities hold everywhere. -/
public section
namespace LastIterate.Panel
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E} [CompactSpace H]
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ}

theorem meanExtension_regular (p : PopulationLossOn H μ loss 1) (ref : H) (hH : Convex ℝ H) :
    ConvexOn ℝ univ (meanExtension p ref) ∧ Continuous (meanExtension p ref) := by
  let _ : Nonempty H := ⟨ref⟩
  let ν := sampleParameterLaw p ref
  let l (x : E) (f : sampleSpace p ref) := extendUnit H f.val x
  have pc : PopulationLossOn univ ν l 1 := {
    joint_measurable := (parameterExtension_continuous p ref).measurable.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    sample_convex := sampleSpace_extension_convex p ref hH
    sample_lipschitz := fun x _ y _ f ↦ by
      simpa only [l,Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one] using
        (extend_lipschitz (sampleSpace_properties p ref f).2).dist_le_mul x y
    anchor := ⟨ref,mem_univ _,extendedSample_integrable p ref _⟩ }
  have hcv := (convexOn_const (populationRisk μ loss ref) (convex_univ (𝕜:=ℝ) (E:=E))).add (pc.convexOn convex_univ)
  have hh := continuousOn_univ.mp ((pc.lipschitzOnWith zero_le_one).continuousOn)
  exact ⟨hcv,continuous_const.add hh⟩

theorem measurable_realization [FiniteDimensional ℝ E] (p : PopulationLossOn H μ loss 1) (ref : H)
    (hH : Convex ℝ H) (a : H) {g : E} (hg : RelativeSupport univ (meanExtension p ref) a g) :
    ∃ s : Z → E, Measurable s ∧ (∫ z, s z ∂μ) = g ∧
      ∀ z, ‖s z‖ ≤ 1 ∧ RelativeSupport H (fun w ↦ loss w z) a (s z) := by
  classical
  let _ : Nonempty H := ⟨ref⟩
  let ν := sampleParameterLaw p ref
  have hin : g ∈ L2Mean ν '' anchorSections p ref a := by
    rw [← subdifferential_interchange p ref hH a]; exact hg
  obtain ⟨u,hu,huMean⟩ := hin
  obtain ⟨s,hs,hS⟩ := exists_measurable_directional_support p ref hH a 0
  let Bad := {f : sampleSpace p ref | ¬RelativeSupport univ (extendUnit H f.val) a (u f)}
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (μ:=ν) (s:=Bad) (ae_iff.mp hu)
  let t := N.piecewise s (fun f ↦ u f)
  have htm : Measurable t := hs.piecewise hNm (Lp.stronglyMeasurable u).measurable
  have hts (f) : RelativeSupport univ (extendUnit H f.val) a (t f) := by
    by_cases hf : f ∈ N
    · simpa [t,hf] using (hS f).2.1
    · simpa [t,hf] using (show RelativeSupport univ (extendUnit H f.val) a (u f) from
        not_not.mp (fun h ↦ hf (hN (show f ∈ Bad from h))))
  have hte : t =ᵐ[ν] fun f ↦ u f := by
    filter_upwards [show ∀ᵐ f ∂ν, f ∉ N by simpa [ae_iff] using hN0] with f hf
    simp [t,hf]
  refine ⟨t ∘ sampleParameter p ref,htm.comp (sampleParameter_measurable p ref),?_,?_⟩
  · exact ((sampleParameter_hasLaw p ref).integral_comp htm.aestronglyMeasurable).trans
      ((integral_congr_ae hte).trans huMean)
  · intro z
    let f := sampleParameter p ref z
    have ht := hts f
    refine ⟨global_support_norm_le (extend_lipschitz (sampleSpace_properties p ref f).2) ht,?_⟩
    intro w hw
    have h := ht w (mem_univ _)
    rw [extend_agrees (sampleSpace_properties p ref f).2 a,
      show extendUnit H f.val w = f.val ⟨w,hw⟩ from extend_agrees (sampleSpace_properties p ref f).2 (⟨w,hw⟩:H)] at h
    change loss a z - loss ref z + ⟪t f,w-a⟫ ≤ loss w z - loss ref z at h
    change loss a z + ⟪t f,w-a⟫ ≤ loss w z
    linarith only [h]

theorem anchor_mean_plane [FiniteDimensional ℝ E] (p : PopulationLossOn H μ loss 1) (ref : H)
    (hH : Convex ℝ H) (a : H) :
    ∃ s : Z → E, Measurable s ∧
      (∀ z, ‖s z‖ ≤ 1 ∧ RelativeSupport H (fun w ↦ loss w z) a (s z)) ∧
      ∀ w ∈ H, populationRisk μ loss a + ⟪∫ z, s z ∂μ,w-a⟫ ≤ populationRisk μ loss w ∧
        -(supportSlope H (populationRisk μ loss) a)*‖w-a‖ ≤ ⟪∫ z, s z ∂μ,w-a⟫ := by
  have hHc : IsCompact H := isCompact_iff_compactSpace.mpr inferInstance
  let o := p.proxObjective zero_le_one hH hHc.isClosed
  obtain ⟨l,hl,hn⟩ := o.exists_minimal_support a.2
  have hrel : RelativeSupport H (meanExtension p ref) a l := by
    intro w hw
    change meanExtension p ref a + ⟪l,w-a⟫ ≤ meanExtension p ref (⟨w,hw⟩:H)
    rw [meanExtension_agrees,meanExtension_agrees]
    exact hl w hw
  obtain ⟨hc,hct⟩ := meanExtension_regular p ref hH
  obtain ⟨g,n,he,hg,hN⟩ := support_normal_decomposition hH hc hct a.2 hrel
  obtain ⟨s,hs,hM,hsup⟩ := measurable_realization p ref hH a hg
  refine ⟨s,hs,hsup,fun w hw ↦ ?_⟩
  rw [hM]
  constructor
  · have h := hg (⟨w,hw⟩:H) (mem_univ _)
    rwa [meanExtension_agrees,meanExtension_agrees] at h
  · have h := (abs_le.mp (abs_real_inner_le_norm l (w-a))).1
    rw [hn]
    have hi : ⟪l,w-a⟫ = ⟪g,w-a⟫ + ⟪n,w-a⟫ := by rw [he,inner_add_left]
    linarith only [h,hi,hN w hw]

end LastIterate.Panel
