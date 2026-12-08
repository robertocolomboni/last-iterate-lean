module
public import LastIterate.Applications.FreshRisk
public import LastIterate.Refinement.MeanSupport
public import LastIterate.ModelBridges.AmbientExtension

/-! Section 4, pp.7–8. For a projected sample subgradient, its conditional
mean is a bounded relative subgradient of the actual population risk.
The supporting vector can depend on the full history and current sample.
The one-step experiment is the original iid experiment; this proof does
not substitute a separate oracle assumption for the paper's sample model. -/
public section
namespace LastIterate
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η G : ℝ} {n : ℕ}
    {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}
    {g : Ω → E}

omit [SecondCountableTopology E] in
/-- Condition the supporting-plane inequality at a fixed feasible
comparator. The history-measurable current point is pulled out of the
inner product and the two fresh losses are replaced by their actual means. -/
theorem FiniteSampleRun.conditional_support_fixed_on {K : Set E} {f : E → Z → ℝ}
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (q : PopulationLossOn K μ f G)
    (heq : ∀ x∈H,∀ s,f x s=loss x s)
    (hη : 0≤η) (hG : 0≤G) (i : Fin n)
    (hg : Measurable[run.filtration (i.val+1)] g)
    (hb : ∀ᵐ ω ∂P, ‖g ω‖≤G)
    (hs : ∀ᵐ ω ∂P,RelativeSupport K (fun v ↦ f v (z i.val ω)) (W i.val ω) (g ω))
    (u : K) :
    ∀ᵐ ω ∂P, populationRisk μ loss (W i.val ω)+
      ⟪P[g | run.filtration i.val] ω,(u:E)-W i.val ω⟫≤populationRisk μ f u := by
  let m := run.filtration i.val
  let := mΩ
  have hm : m≤mΩ := run.filtration.le i.val
  have hW : Measurable[m] (W i.val) := run.adapted i.val i.isLt.le
  let C (ω : Ω) := (u:E)-W i.val ω
  let A (ω : Ω) := ⟪C ω,g ω⟫
  have hCm : Measurable[m] C := measurable_const.sub (measurable_subtype_coe.comp hW)
  have hg_m : Measurable g := hg.mono (run.filtration.le _) le_rfl
  have hbound : ∀ᵐ ω ∂P,‖C ω‖≤‖(u:E)-x₀‖+i.val*(η*G) := by
    filter_upwards [run.steps,run.initial] with ω hstep h₀
    have hh := hstep.from_start hη hG (fun j _ ↦ (W j ω).2) i.isLt.le
    rw [h₀] at hh
    have hnorm := norm_sub_le_norm_sub_add_norm_sub (u:E) (x₀:E) (W i.val ω:E)
    rw [norm_sub_rev (x₀:E) (W i.val ω:E)] at hnorm
    exact hnorm.trans (add_le_add (le_refl _) hh)
  have hCL : MemLp C 2 P := MemLp.of_bound ((hCm.mono hm le_rfl).aestronglyMeasurable) _ hbound
  have hgL : MemLp g 2 P := MemLp.of_bound hg_m.aestronglyMeasurable G hb
  have hAi : Integrable A P := by
    apply (hCL.norm.integrable_mul hgL.norm).mono'
      (hCL.aestronglyMeasurable.inner (𝕜:=ℝ) hgL.aestronglyMeasurable)
    exact ae_of_all _ fun ω ↦ by simpa [A] using abs_real_inner_le_norm (C ω) (g ω)
  have hgm : Integrable g P := hgL.integrable (by norm_num)
  obtain ⟨_,hwi,hw⟩ := run.raw_fresh_risk p hη hG i
  have hu_m : Measurable (f (u:E)) :=
    q.joint_measurable.comp (measurable_const.prodMk measurable_id)
  have hui : Integrable (fun ω ↦ f (u:E) (z i.val ω)) P := by
    apply (integrable_map_measure hu_m.aestronglyMeasurable (run.observed i).aemeasurable).mp
    rw [run.law i]
    exact q.integrable u.2
  have hu : P[fun ω ↦ f (u:E) (z i.val ω) | m] =ᵐ[P] fun _ ↦ populationRisk μ f u :=
    condExp_fresh_sample (F:=fun q : Ω×Z ↦ f u q.2) hm (run.observed i) (run.fresh_indep i)
      (run.law i) (hu_m.comp measurable_snd) hui
  have hw' : P[fun ω ↦ loss (W i.val ω) (z i.val ω) | m] =ᵐ[P]
      fun ω ↦ populationRisk μ loss (W i.val ω) := hw
  have hpt : A≤ᵐ[P] fun ω ↦ f (u:E) (z i.val ω)-loss (W i.val ω) (z i.val ω) := by
    filter_upwards [hs] with ω h
    change ⟪(u:E)-W i.val ω,g ω⟫≤f (u:E) (z i.val ω)-loss (W i.val ω) (z i.val ω)
    rw [real_inner_comm]
    have h' := h u u.2
    change f (W i.val ω) (z i.val ω) + ⟪g ω,(u:E)-W i.val ω⟫ ≤
      f (u:E) (z i.val ω) at h'
    rw [heq _ (W i.val ω).2 _] at h'
    linarith only [h']
  have hce := condExp_mono (m:=m) hAi (hui.sub hwi) hpt
  have hpull : P[A | m] =ᵐ[P] fun ω ↦ ⟪C ω,P[g | m] ω⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hCm.stronglyMeasurable hAi hgm
  filter_upwards [hce,hpull,condExp_sub hui hwi m,hu,hw'] with ω h h1 h2 h3 h4
  rw [h1,h2,Pi.sub_apply,h3,h4] at h
  change ⟪(u:E)-W i.val ω,P[g | m] ω⟫≤
    populationRisk μ f u-populationRisk μ loss (W i.val ω) at h
  rw [real_inner_comm] at h
  linarith only [h]

omit [SecondCountableTopology E] in
theorem FiniteSampleRun.conditional_support_fixed
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hη : 0≤η) (hG : 0≤G) (i : Fin n)
    (hg : Measurable[run.filtration (i.val+1)] g)
    (hb : ∀ᵐ ω ∂P, ‖g ω‖≤G)
    (hs : ∀ᵐ ω ∂P,RelativeSupport H (fun v ↦ loss v (z i.val ω)) (W i.val ω) (g ω))
    (u : H) :
    ∀ᵐ ω ∂P, populationRisk μ loss (W i.val ω)+
      ⟪P[g | run.filtration i.val] ω,(u:E)-W i.val ω⟫≤populationRisk μ loss u :=
  run.conditional_support_fixed_on p p (fun _ _ _ ↦ rfl) hη hG i hg hb hs u

/-- On ONE full-measure event the conditional mean is a support for all
feasible comparators, with norm at most the same G. A countable dense test
set and continuity remove the dependence of the null set on the comparator. -/
theorem FiniteSampleRun.conditional_sample_support
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hη : 0≤η) (hG : 0≤G) (i : Fin n)
    (hg : Measurable[run.filtration (i.val+1)] g)
    (hb : ∀ᵐ ω ∂P, ‖g ω‖≤G)
    (hs : ∀ᵐ ω ∂P,RelativeSupport H (fun v ↦ loss v (z i.val ω)) (W i.val ω) (g ω)) :
    ∀ᵐ ω ∂P, ‖P[g | run.filtration i.val] ω‖≤G ∧
      RelativeSupport H (populationRisk μ loss) (W i.val ω) (P[g | run.filtration i.val] ω) := by
  obtain ⟨D,hD,hden⟩ := TopologicalSpace.exists_countable_dense H
  have := hD.to_subtype
  have htests := ae_all_iff.mpr (fun u : D ↦ run.conditional_support_fixed p hη hG i hg hb hs u.val)
  have hnorm := ae_bdd_norm_condExp_of_ae_bdd_norm (m:=run.filtration i.val) hb
  filter_upwards [htests,hnorm] with ω hw hnorm'
  refine ⟨hnorm',?_⟩
  intro v hv
  by_contra! hbad
  let A : Set H := {u | populationRisk μ loss u < populationRisk μ loss (W i.val ω)+
    ⟪P[g | run.filtration i.val] ω,(u:E)-W i.val ω⟫}
  have hopen : IsOpen A :=
    isOpen_lt (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith hG).continuousOn)
      (continuous_const.add ((innerSL ℝ _).continuous.comp (continuous_subtype_val.sub continuous_const)))
  obtain ⟨u,hu,hlt⟩ := hden.exists_mem_open hopen ⟨⟨v,hv⟩,hbad⟩
  exact (hw ⟨u,hu⟩).not_gt hlt

/-- The same CONDITIONAL mean also supports the population of the concrete
ambient extension, globally. Thus even the usual ambient formulation of
a stochastic subgradient oracle is obtained, on the original observations
and history and with the constrained projected update unchanged. -/
theorem FiniteSampleRun.conditional_ambient_support
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hη : 0≤η) (hG : 0<G) (i : Fin n)
    (hg : Measurable[run.filtration (i.val+1)] g)
    (hb : ∀ᵐ ω ∂P, ‖g ω‖≤G)
    (hs : ∀ᵐ ω ∂P,RelativeSupport H (fun v ↦ loss v (z i.val ω)) (W i.val ω) (g ω)) :
    ∀ᵐ ω ∂P, ‖P[g | run.filtration i.val] ω‖≤G ∧
      RelativeSupport univ (populationRisk μ (ambientLoss H loss G)) (W i.val ω)
        (P[g | run.filtration i.val] ω) := by
  let f := ambientLoss H loss G
  have q : PopulationLossOn univ μ f G := p.ambient_population hG
  have hsupport : ∀ᵐ ω ∂P,RelativeSupport univ (fun v ↦ f v (z i.val ω)) (W i.val ω) (g ω) := by
    filter_upwards [hb,hs] with ω h1 h2
    exact p.ambient_support_of_relative hG (W i.val ω).2 _ h1 h2
  obtain ⟨D,hD,hden⟩ := TopologicalSpace.exists_countable_dense E
  have := hD.to_subtype
  have htests := ae_all_iff.mpr (fun u : D ↦ run.conditional_support_fixed_on p q
    (fun _ hx s ↦ p.ambient_loss_agrees hG hx s) hη hG.le i hg hb hsupport ⟨u.val,mem_univ _⟩)
  have hnorm := ae_bdd_norm_condExp_of_ae_bdd_norm (m:=run.filtration i.val) hb
  filter_upwards [htests,hnorm] with ω hw hn
  refine ⟨hn,?_⟩
  intro v _
  change populationRisk μ f (W i.val ω)+⟪P[g | run.filtration i.val] ω,v-W i.val ω⟫≤populationRisk μ f v
  rw [show populationRisk μ f (W i.val ω)=populationRisk μ loss (W i.val ω) from
    p.ambient_risk_agrees hG (W i.val ω).2]
  by_contra! hbad
  let A : Set E := {u | populationRisk μ f u < populationRisk μ loss (W i.val ω)+
    ⟪P[g | run.filtration i.val] ω,u-W i.val ω⟫}
  have hc : Continuous (populationRisk μ f) :=
    continuousOn_univ.mp (q.lipschitzOnWith hG.le).continuousOn
  have hopen : IsOpen A := isOpen_lt hc (continuous_const.add
    ((innerSL ℝ _).continuous.comp (continuous_id.sub continuous_const)))
  obtain ⟨u,hu,hlt⟩ := hden.exists_mem_open hopen ⟨v,hbad⟩
  exact (hw ⟨u,hu⟩).not_gt hlt

end LastIterate
