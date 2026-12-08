module
public import LastIterate.Panel.Extension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Probability.HasLaw

/-! The actual normalized-loss compactum and pushforward measure used by
the sample-subgradient construction. In particular the observation space Z
needs only its given measurable space, not a topology or a Borel embedding. -/
public section
namespace LastIterate.Panel
open Set MeasureTheory Metric ProbabilityTheory

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ}

theorem normalized_slice_lipschitz (p : PopulationLossOn H μ loss 1) (ref : H) (z : Z) :
    LipschitzWith 1 (fun u : H ↦ loss u z-loss ref z) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq,sub_sub_sub_cancel_right]
  change _ ≤ 1 * dist (u:E) (v:E)
  rw [dist_eq_norm]
  exact p.sample_lipschitz u u.2 v v.2 z

@[expose] noncomputable def sampleMap (p : PopulationLossOn H μ loss 1) (ref : H) (z : Z) : C(H,ℝ) :=
  ⟨_, (normalized_slice_lipschitz p ref z).continuous⟩

theorem sampleMap_measurable [CompactSpace H] [SecondCountableTopology H]
    (p : PopulationLossOn H μ loss 1) (ref : H) : Measurable (sampleMap p ref) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  have hs (u : H) : Measurable (fun z ↦ loss u z) :=
    p.joint_measurable.comp ((measurable_const (a := u)).prodMk measurable_id)
  exact fun u ↦ (hs u).sub (hs ref)

/-- Compactness is in the uniform norm, not a pointwise product topology.
Each function has range in the same closed interval because its anchor
value vanishes. The normalized functions are uniformly equicontinuous. -/
theorem sampleMap_compact_closure [CompactSpace H] (p : PopulationLossOn H μ loss 1) (ref : H) :
    IsCompact (closure (range (sampleMap p ref))) := by
  let e := (ContinuousMap.isometryEquivBoundedOfCompact (α := H) (β := ℝ)).toHomeomorph
  let A := e '' range (sampleMap p ref)
  have hA (f : A) : ∃ z : Z, f.val = e (sampleMap p ref z) := by
    obtain ⟨_,⟨z,rfl⟩,he⟩ := f.2
    exact ⟨z,he.symm⟩
  let R := diam (Set.univ : Set H)
  have hrange (f : BoundedContinuousFunction H ℝ) (x : H) (hf : f ∈ A) : f x ∈ closedBall 0 R := by
    obtain ⟨z,he⟩ := hA ⟨f,hf⟩
    change f = e (sampleMap p ref z) at he
    rw [he]
    change dist (loss x z-loss ref z) 0 ≤ R
    rw [Real.dist_eq,sub_zero]
    have h := p.sample_lipschitz x x.2 ref ref.2 z
    rw [one_mul,←dist_eq_norm] at h
    exact h.trans (dist_le_diam_of_mem (isCompact_univ (X := H)).isBounded (mem_univ x) (mem_univ ref))
  have heq : Equicontinuous (fun f : A ↦ (f.val : H → ℝ)) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε,hε,fun y hy f ↦ ?_⟩
    obtain ⟨z,hz⟩ := hA f
    rw [hz]
    exact ((normalized_slice_lipschitz p ref z).dist_le_mul x y).trans_lt
      (by simpa [dist_comm x y] using hy)
  have hc := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0:ℝ) R) A hrange heq
  rw [show A = e '' range (sampleMap p ref) from rfl,←e.image_closure] at hc
  simpa using hc.image e.symm.continuous

/-- The compact support space here means the whole closure of the value
range; it is *not* an assumed Borel model of the original sample space. -/
@[expose] noncomputable def sampleSpace (p : PopulationLossOn H μ loss 1) (ref : H) :
    Set C(H,ℝ) := closure (range (sampleMap p ref))

@[expose] noncomputable def sampleParameter (p : PopulationLossOn H μ loss 1) (ref : H) (z : Z) :
    sampleSpace p ref := ⟨sampleMap p ref z, subset_closure (mem_range_self z)⟩

theorem sampleParameter_measurable [CompactSpace H] [SecondCountableTopology H]
    (p : PopulationLossOn H μ loss 1) (ref : H) : Measurable (sampleParameter p ref) :=
  (sampleMap_measurable p ref).subtype_mk

@[expose] noncomputable def sampleParameterLaw (p : PopulationLossOn H μ loss 1) (ref : H) :
    Measure (sampleSpace p ref) := μ.map (sampleParameter p ref)

theorem sampleParameter_hasLaw [CompactSpace H] [SecondCountableTopology H]
    (p : PopulationLossOn H μ loss 1) (ref : H) :
    HasLaw (sampleParameter p ref) (sampleParameterLaw p ref) μ :=
  ⟨(sampleParameter_measurable p ref).aemeasurable,rfl⟩

instance sampleParameterLaw_probability [CompactSpace H] [SecondCountableTopology H]
    [IsProbabilityMeasure μ] (p : PopulationLossOn H μ loss 1) (ref : H) :
    IsProbabilityMeasure (sampleParameterLaw p ref) :=
  (Measure.isProbabilityMeasure_map_iff (sampleParameter_measurable p ref).aemeasurable).mpr inferInstance

theorem sampleSpace_properties (p : PopulationLossOn H μ loss 1) (ref : H)
    (f : sampleSpace p ref) : f.val ref = 0 ∧ LipschitzWith 1 f.val := by
  constructor
  · have hclosed : IsClosed {g : C(H,ℝ) | g ref = 0} := isClosed_eq (continuous_eval_const _) continuous_const
    apply closure_minimal (s := range (sampleMap p ref)) _ hclosed f.2
    rintro _ ⟨z,rfl⟩
    exact sub_self _
  · have hclosed : IsClosed {g : C(H,ℝ) | LipschitzWith 1 g} :=
      (isClosed_setOfPred_lipschitzWith 1).preimage (continuous_pi fun x ↦ continuous_eval_const x)
    apply closure_minimal (s := range (sampleMap p ref)) _ hclosed f.2
    rintro _ ⟨z,rfl⟩
    exact normalized_slice_lipschitz p ref z

/-- Uniform limits in the compactum retain sample convexity. This step
matters: a deterministic parameter in the closure is not necessarily
the loss of an observation, even up to a change on a null set. -/
theorem sampleSpace_extension_convex (p : PopulationLossOn H μ loss 1) (ref : H)
    (hh : Convex ℝ H) (f : sampleSpace p ref) : ConvexOn ℝ univ (extendUnit H f.val) := by
  let _ : Nonempty H := ⟨ref⟩
  let F := extendUnit H f.val
  have hl := (sampleSpace_properties p ref f).2
  have eqF : (fun u : H ↦ F u) = (f.val : H → ℝ) :=
    funext (fun u ↦ extend_agrees hl u)
  have hc : ConvexOn ℝ H F := by
    refine ⟨hh,?_⟩
    intro x hx y hy a b ha hb hab
    let u : H := ⟨x,hx⟩
    let v : H := ⟨y,hy⟩
    let w : H := ⟨a • x+b • y,hh hx hy ha hb hab⟩
    let good := {g : C(H,ℝ) | g w ≤ a*g u+b*g v}
    have closed : IsClosed good := isClosed_le (continuous_eval_const w)
      ((continuous_const.mul (continuous_eval_const u)).add (continuous_const.mul (continuous_eval_const v)))
    have good_all : range (sampleMap p ref) ⊆ good := by
      rintro _ ⟨z,rfl⟩
      have h := (p.sample_convex z).2 hx hy ha hb hab
      change loss _ z-loss ref z ≤ a*(loss x z-loss ref z)+b*(loss y z-loss ref z)
      simp only [smul_eq_mul] at h
      nlinarith only [h,congrArg (fun s : ℝ ↦ s*loss ref z) hab]
    have h := closure_minimal good_all closed f.2
    change f.val w ≤ a*f.val u+b*f.val v at h
    change F w ≤ a*F u+b*F v
    simpa only [← congrFun eqF w,← congrFun eqF u,← congrFun eqF v] using h
  have h := extend_convex hc (eqF ▸ hl)
  rwa [eqF] at h

theorem parameterExtension_continuous [CompactSpace H] (p : PopulationLossOn H μ loss 1) (ref : H) :
    Continuous (fun q : E × sampleSpace p ref ↦ extendUnit H q.2.val q.1) := by
  let _ : Nonempty H := ⟨ref⟩
  let incl (f : sampleSpace p ref) : {g : C(H,ℝ) // LipschitzWith 1 g} :=
    ⟨f.val,(sampleSpace_properties p ref f).2⟩
  have hm : Continuous incl := continuous_subtype_val.subtype_mk _
  exact extend_joint_continuous.comp (continuous_fst.prodMk (hm.comp continuous_snd))

end LastIterate.Panel
