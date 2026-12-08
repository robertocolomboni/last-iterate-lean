module
public import LastIterate.Normalization.Bounded

/-! Orthonormal change of coordinates transports the entire experiment,
not just its rate: observations, history and all comparator quantifiers
are unchanged. In particular ℝ may use the d=1 main estimates. -/
@[expose] public section
namespace LastIterate.Coordinates
open Set MeasureTheory ProbabilityTheory Signs
variable {E F Z Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Z] [MeasurableSpace Ω] {H : Set E} {μ : Measure Z} {P : Measure Ω}
    {loss : E → Z → ℝ} {G η : ℝ} (e : E ≃ₗᵢ[ℝ] F)
def domain (e : E ≃ₗᵢ[ℝ] F) (H : Set E) := e.symm ⁻¹' H
def point (x : H) : domain e H := ⟨e x,by change e.symm (e x) ∈ H; simp⟩
def back (x : domain e H) : H := ⟨e.symm x,x.2⟩
theorem point_meas : Measurable (point e (H:=H)) := (e.continuous.measurable.comp measurable_subtype_coe).subtype_mk
theorem back_meas : Measurable (back e (H:=H)) := (e.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk
section
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
theorem closed (hc : IsClosed H) : IsClosed (domain e H) := hc.preimage e.symm.continuous
theorem convex (hc : Convex ℝ H) : Convex ℝ (domain e H) := hc.linear_preimage e.symm.toLinearEquiv.toLinearMap
theorem norm_back (x y : F) : ‖e.symm x-e.symm y‖=‖x-y‖ := by rw [← map_sub,e.symm.norm_map]
theorem diameter {B : ℝ} (h : ∀ x∈H,∀ y∈H,‖x-y‖≤B) :
    ∀ x∈domain e H,∀ y∈domain e H,‖x-y‖≤B := fun x hx y hy ↦ (norm_back e x y).ge.trans (h _ hx _ hy)
theorem risk (x : H) : excessRisk (domain e H) μ (fun y ↦ loss (e.symm y)) (point e x) =
    excessRisk H μ loss x := by
  have him : populationRisk μ (fun y ↦ loss (e.symm y)) '' domain e H = populationRisk μ loss '' H := by
    ext t; constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨e.symm v,hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨e v,by simpa [domain] using hv,by simp [populationRisk]⟩
  simp only [excessRisk,optimalRisk,him,point,populationRisk,e.symm_apply_apply]
end
theorem population (p : PopulationLossOn H μ loss G) :
    PopulationLossOn (domain e H) μ (fun v ↦ loss (e.symm v)) G := by
  refine ⟨p.joint_measurable.comp (((back_meas e).comp measurable_fst).prodMk measurable_snd),?_,?_,?_⟩
  · intro z; exact (p.sample_convex z).comp_linearMap e.symm.toLinearEquiv.toLinearMap
  · intro x hx y hy z; rw [← norm_back e x y]; exact p.sample_lipschitz _ hx _ hy z
  · obtain ⟨a,ha,hi⟩ := p.anchor
    exact ⟨e a,by simpa [domain] using ha,by simpa using hi⟩

theorem run {n : ℕ} {x₀ : H} {s : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} (r : FiniteSampleRun P μ H loss η G n x₀ s W z) :
    FiniteSampleRun P μ (domain e H) (fun y ↦ loss (e.symm y)) η G n (point e x₀) s (fun i ↦ point e ∘ W i) z := by
  refine ⟨r.seed_le,r.observed,r.iid_independent,r.law,r.seed_independent,
    r.initial.mono (fun _ h ↦ congrArg (point e) h),fun i hi ↦ (point_meas e).comp (r.adapted i hi),?_⟩
  filter_upwards [r.steps] with ω h
  intro i hi v hv
  have he (x : E) : ‖e x-v‖=‖x-e.symm v‖ := by rw [← norm_back e (e x) v,e.symm_apply_apply]
  simp only [Function.comp_apply,point,he,e.symm_apply_apply]
  exact h i hi _ hv

noncomputable def scalar : ℝ ≃ₗᵢ[ℝ] RowVector 1 :=
  ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (Module.finrank_self ℝ))).repr

end LastIterate.Coordinates
