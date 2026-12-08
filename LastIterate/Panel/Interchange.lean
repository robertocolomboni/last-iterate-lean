module
public import LastIterate.Panel.MeanExtension

/-! Exact subdifferentiation under the integral, for the actual law
of normalized sample losses. -/
public section
namespace LastIterate.Panel
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem globalSupport_closed (F : E → ℝ) (a : E) : IsClosed {g | RelativeSupport univ F a g} := by
  have h : {g | RelativeSupport univ F a g} = ⋂ w : E, {g | F a + ⟪g,w-a⟫ ≤ F w} := by
    ext g; simp [RelativeSupport]
  rw [h]
  exact isClosed_iInter fun w ↦ isClosed_le (continuous_const.add (continuous_id.inner continuous_const)) continuous_const

theorem globalSupport_convex (F : E → ℝ) (x : E) : Convex ℝ {g | RelativeSupport univ F x g} := by
  intro g hg h hh c d hc hd hcd w hw
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  nlinarith only [mul_le_mul_of_nonneg_left (hg w hw) hc, mul_le_mul_of_nonneg_left (hh w hw) hd,
    congrArg (fun s : ℝ ↦ s*F x) hcd,congrArg (fun s : ℝ ↦ s*F w) hcd]

variable {Z : Type*} [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Z] {H : Set E} [CompactSpace H]
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ}

@[expose] noncomputable def anchorSections (p : PopulationLossOn H μ loss 1) (ref : H) (a : E) :
    Set (Lp E 2 (sampleParameterLaw p ref)) :=
  L2Selections (sampleParameterLaw p ref) (fun f ↦ {g | RelativeSupport univ (extendUnit H f.val) a g})

omit [BorelSpace E] in
theorem section_mean_support (p : PopulationLossOn H μ loss 1) (ref : H) (a : E)
    {u : Lp E 2 (sampleParameterLaw p ref)} (hu : u ∈ anchorSections p ref a) :
    RelativeSupport univ (meanExtension p ref) a (L2Mean (sampleParameterLaw p ref) u) := by
  intro w _
  let ν := sampleParameterLaw p ref
  have hi : Integrable (fun f ↦ u f) ν := (Lp.memLp u).integrable (by norm_num)
  have hi' : Integrable (fun f ↦ ⟪u f,w-a⟫) ν := hi.inner_const _
  have he : (∫ f, ⟪u f,w-a⟫ ∂ν) = ⟪L2Mean ν u,w-a⟫ := by
    calc _ = ∫ f, ⟪w-a,u f⟫ ∂ν := integral_congr_ae (.of_forall (fun _ ↦ real_inner_comm _ _))
         _ = ⟪w-a, ∫ f, u f ∂ν⟫ := integral_inner hi _
         _ = _ := real_inner_comm _ _
  have le := integral_mono_ae ((extendedSample_integrable p ref a).add hi') (extendedSample_integrable p ref w)
    (Filter.Eventually.mono hu (fun f h ↦ h w (mem_univ _)))
  simp only [Pi.add_apply] at le
  rw [integral_add (extendedSample_integrable p ref a) hi',he] at le
  dsimp only [meanExtension]
  linarith only [le]

/-- No closure, completion of the original observation space, or
direction-dependent change of law in this equality. -/
theorem subdifferential_interchange [FiniteDimensional ℝ E] (p : PopulationLossOn H μ loss 1)
    (ref : H) (hH : Convex ℝ H) (a : E) :
    {g | RelativeSupport univ (meanExtension p ref) a g} =
      (L2Mean (sampleParameterLaw p ref)) '' anchorSections p ref a := by
  let _ : Nonempty H := ⟨ref⟩
  let ν := sampleParameterLaw p ref
  let F (f : sampleSpace p ref) := {g | RelativeSupport univ (extendUnit H f.val) a g}
  let C := L2Mean (E:=E) ν '' anchorSections p ref a
  have hcv : Convex ℝ C := (selectionSet_convex (μ:=ν) F (fun f ↦ globalSupport_convex _ _)).linear_image
    (L2Mean (E:=E) ν).toLinearMap
  have hcomp : IsCompact C := compact_means F (fun f ↦ globalSupport_convex _ _)
    (fun f ↦ globalSupport_closed _ _) (fun f _ hg ↦ global_support_norm_le
      (extend_lipschitz (sampleSpace_properties p ref f).2) hg)
  apply Set.Subset.antisymm
  · intro g hg
    change g ∈ C
    by_contra hnot
    obtain ⟨T,b,hT,hb⟩ := geometric_hahn_banach_closed_point hcv hcomp.isClosed hnot
    let v := (InnerProductSpace.toDual ℝ E).symm T
    have eval (x : E) : ⟪x,v⟫ = T x := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
    obtain ⟨s,hs,hsf,ht⟩ := exists_test_mean p ref hH a v
    have hs2 : MemLp s 2 ν := MemLp.of_bound hs.aestronglyMeasurable 1 (.of_forall (fun f ↦ (hsf f).1))
    let u := hs2.toLp s
    have hu : u ∈ anchorSections p ref a := by
      filter_upwards [hs2.coeFn_toLp] with f hf
      exact hf.symm ▸ (hsf f).2
    have hmean : (∫ f, s f ∂ν) ∈ C := by
      refine ⟨u,hu,?_⟩
      exact integral_congr_ae hs2.coeFn_toLp
    have hle : ⟪g,v⟫ ≤ ⟪∫ f, s f ∂ν,v⟫ := by
      apply ge_of_tendsto' ht
      intro i
      have h := hg (a+testStep i • v) (mem_univ _)
      rw [add_sub_cancel_left,real_inner_smul_right] at h
      rw [testQuot,le_div_iff₀ (testStep_pos i)]
      linarith only [h]
    rw [eval,eval] at hle
    exact (hT _ hmean).not_ge (hb.le.trans hle)
  · rintro _ ⟨u,hu,rfl⟩
    exact section_mean_support p ref a hu

end LastIterate.Panel
