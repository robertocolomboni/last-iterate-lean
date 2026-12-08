module
public import LastIterate.Exact.MeasurableEnvelope
import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth surrogate samples on the original feasible set, with the
original-risk evaluation error at the original minimizer. -/
@[expose] public section
namespace LastIterate.Exact
open Set Real Refinement MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E}
    {μ : Measure Z} {loss : E → Z → ℝ} {G η : ℝ}
namespace EnvelopeData
variable (P : EnvelopeData H μ loss G)

omit [BorelSpace E] in
theorem displacement (hη : 0<η) {x : E} (hx : x∈H) (z : Z) :
    ‖x-(P.obj z).prox η hη x‖≤η*G := by
  have hs := support_gain (P.obj z) hη hx
  rw [(P.obj z).proxDisplacement_eq hη] at hs
  have h := (le_abs_self _).trans (P.data.sample_lipschitz x hx _ ((P.obj z).prox_spec hη x).1 z)
  have hp := (div_le_iff₀ hη).mp (hs.trans h)
  by_contra! he
  nlinarith only [hp,mul_pos (sub_pos.mpr he) (show 0<‖x-(P.obj z).prox η hη x‖ by
    exact (mul_nonneg hη.le P.bound_nonneg).trans_lt he)]

omit [BorelSpace E] in
theorem gr_bound (hη : 0<η) {x : E} (hx : x∈H) (z : Z) : ‖P.gr hη x z‖≤G := by
  rw [gr,grad,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hη)]
  exact (inv_mul_le_iff₀ hη).mpr (P.displacement hη hx z)

omit [BorelSpace E] in
theorem sample_bias (hη : 0<η) {x : E} (hx : x∈H) (z : Z) :
    0≤loss x z-P.env hη x z ∧ loss x z-P.env hη x z≤η*G^2/2 := by
  refine ⟨sub_nonneg.mpr (by simpa [env] using moreau_test (P.obj z) hη x hx),?_⟩
  let p := (P.obj z).prox η hη x
  have h := (le_abs_self _).trans (P.data.sample_lipschitz x hx p ((P.obj z).prox_spec hη x).1 z)
  rw [env,moreau,(P.obj z).proxDisplacement_eq hη]
  change loss x z-(loss p z+‖x-p‖^2/(2*η))≤_
  field_simp; nlinarith only [mul_le_mul_of_nonneg_right h hη.le,sq_nonneg (η*G-‖x-p‖)]

omit [BorelSpace E] in
theorem sample_env_lip (hη : 0<η) (z : Z) {x y : E} (hx : x∈H) (hy : y∈H) :
    |P.env hη x z-P.env hη y z|≤G*‖x-y‖ := by
  have hd (x : E) (_ : x∈H) := (envelope_hasGradientAt (P.obj z) hη x).hasFDerivAt.hasFDerivWithinAt (s:=H)
  have hn (x : E) (hx : x∈H) : ‖InnerProductSpace.toDual ℝ E (grad (P.obj z) hη x)‖≤G := by
    rw [LinearIsometryEquiv.norm_map]; exact P.gr_bound hη hx z
  exact ((P.obj z).convex.1.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hn hy hx)

theorem surrogate [IsProbabilityMeasure μ] (hη : 0<η) : PopulationLossOn H μ (P.env hη) G := by
  refine ⟨(P.env_joint hη).comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd),
    fun z ↦ (envelope_convex (P.obj z) hη).subset (subset_univ _) (P.obj z).convex.1,
    fun _ hx _ hy z ↦ P.sample_env_lip hη z hx hy,?_⟩
  obtain ⟨a,ha,hia⟩ := P.data.anchor
  refine ⟨a,ha,?_⟩
  have hm := (P.env_joint hη).comp ((measurable_const (a:=a)).prodMk measurable_id)
  apply (hia.norm.add (integrable_const (η*G^2/2))).mono' hm.aestronglyMeasurable
  refine .of_forall fun z ↦ ?_
  have h := P.sample_bias hη ha z
  change |P.env hη a z|≤|loss a z|+η*G^2/2
  exact abs_le.mpr ⟨by linarith only [h.2,neg_le_abs (loss a z)],by
    linarith only [h.1,le_abs_self (loss a z),mul_nonneg hη.le (sq_nonneg G)]⟩

theorem population_bias [IsProbabilityMeasure μ] (hη : 0<η) {x : E} (hx : x∈H) :
    0≤populationRisk μ loss x-populationRisk μ (P.env hη) x ∧
    populationRisk μ loss x-populationRisk μ (P.env hη) x≤η*G^2/2 := by
  have hs := P.surrogate hη
  have hi : Integrable (fun z ↦ loss x z-P.env hη x z) μ := (P.data.integrable hx).sub (hs.integrable hx)
  rw [populationRisk,populationRisk,← integral_sub (P.data.integrable hx) (hs.integrable hx)]
  refine ⟨integral_nonneg (fun z ↦ (P.sample_bias hη hx z).1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const _) (fun z ↦ (P.sample_bias hη hx z).2)

theorem risk_transfer [IsProbabilityMeasure μ] (hη : 0<η) {x u : E} (hx : x∈H) (hu : u∈H)
    (hmin : IsMinOn (populationRisk μ loss) H u) :
    excessRisk H μ loss x≤populationRisk μ (P.env hη) x-populationRisk μ (P.env hη) u+η*G^2/2 := by
  rw [excessRisk,optimalRisk_eq_of_min hu hmin]
  linarith only [(P.population_bias hη hx).2,(P.population_bias hη hu).1]

omit [BorelSpace E] in
theorem step_iff (hη : 0<η) (x y : E) (z : Z) :
    IsExactProx H (fun v ↦ loss v z) η x y ↔ y=x-η • P.gr hη x z := by
  rw [gr,grad_step]
  exact ⟨fun h ↦ h.unique ((P.obj z).prox_spec hη x) hη (P.obj z).convex,
    fun h ↦ h ▸ (P.obj z).prox_spec hη x⟩
end EnvelopeData

theorem prox_envelope [IsProbabilityMeasure μ] (P : EnvelopeData H μ loss G) (hη : 0<η) :
    PopulationLossOn H μ (P.env hη) G ∧
    Measurable (fun q : E × Z ↦ P.env hη q.1 q.2) ∧ Measurable (fun q : E × Z ↦ P.gr hη q.1 q.2) ∧
    (∀ z,ConvexOn ℝ univ (fun x ↦ P.env hη x z) ∧
      LipschitzWith (η⁻¹.toNNReal) (fun x ↦ P.gr hη x z) ∧
      ∀ x,HasGradientAt (fun y ↦ P.env hη y z) (P.gr hη x z) x) ∧
    (∀ z x, x∈H → ‖P.gr hη x z‖≤G ∧ 0≤loss x z-P.env hη x z ∧ loss x z-P.env hη x z≤η*G^2/2) ∧
    (∀ x y z,IsExactProx H (fun v ↦ loss v z) η x y ↔ y=x-η • P.gr hη x z) ∧
    (∀ x∈H, ∀ u∈H,IsMinOn (populationRisk μ loss) H u → excessRisk H μ loss x≤
      populationRisk μ (P.env hη) x-populationRisk μ (P.env hη) u+η*G^2/2) :=
  ⟨P.surrogate hη,P.env_joint hη,P.gr_joint hη,fun z ↦ ⟨envelope_convex (P.obj z) hη,grad_lip (P.obj z) hη,
    envelope_hasGradientAt (P.obj z) hη⟩,fun z _ hx ↦ ⟨P.gr_bound hη hx z,P.sample_bias hη hx z⟩,
    P.step_iff hη,fun _ hx _ hu hmin ↦ P.risk_transfer hη hx hu hmin⟩
end
end LastIterate.Exact
