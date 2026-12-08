module
public import LastIterate.Exact.EnvelopeRisk
/-! Integrability of each ambient envelope and gradient, and the *centered*
second-moment bound on the feasible set (no extra factor four). -/
@[expose] public section
namespace LastIterate.Exact.EnvelopeData
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E}
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {G η : ℝ}
variable (P : EnvelopeData H μ loss G)

omit [BorelSpace E] [IsProbabilityMeasure μ] in
theorem gr_diff_le (hη : 0<η) (x y : E) (z : Z) :
    ‖P.gr hη x z-P.gr hη y z‖≤η⁻¹*‖x-y‖ := by
  simpa only [gr,dist_eq_norm,Real.coe_toNNReal _ (inv_pos.mpr hη).le] using (grad_lip (P.obj z) hη).dist_le_mul x y

theorem gr_integrable (hη : 0<η) (x : E) : Integrable (P.gr hη x) μ := by
  obtain ⟨a,ha,-⟩ := P.data.anchor
  have hm := (P.gr_joint hη).comp ((measurable_const (a:=x)).prodMk measurable_id)
  apply Integrable.of_bound hm.aestronglyMeasurable (G+η⁻¹*‖x-a‖)
  exact .of_forall fun z ↦ (norm_le_norm_add_norm_sub' _ (P.gr hη a z)).trans
    (add_le_add (P.gr_bound hη ha z) (P.gr_diff_le hη x a z))

theorem env_integrable (hη : 0<η) (x : E) : Integrable (P.env hη x) μ := by
  obtain ⟨a,ha,-⟩ := P.data.anchor
  have hia := (P.surrogate hη).integrable ha
  let b := G*‖x-a‖+‖x-a‖^2/(2*η)
  apply (hia.norm.add (integrable_const b)).mono' ((P.env_joint hη).comp
    ((measurable_const (a:=x)).prodMk measurable_id)).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  have hl := envelope_support (P.obj z) hη a x
  have hu := (envelope_remainder (P.obj z) hη a x).2
  have hinner := (abs_real_inner_le_norm (P.gr hη a z) (x-a)).trans
    (mul_le_mul_of_nonneg_right (P.gr_bound hη ha z) (norm_nonneg _))
  change P.env hη a z+⟪P.gr hη a z,x-a⟫≤P.env hη x z at hl
  change P.env hη x z-P.env hη a z-⟪P.gr hη a z,x-a⟫≤_ at hu
  change |P.env hη x z|≤|P.env hη a z|+b
  dsimp [b]
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu,(abs_le.mp hinner).1,(abs_le.mp hinner).2,
    le_abs_self (P.env hη a z),neg_le_abs (P.env hη a z),div_nonneg (sq_nonneg ‖x-a‖) (by positivity : 0≤2*η)]

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem mean_inner {g : Z → E} (hg : Integrable g μ) (v : E) :
    (∫ z,⟪g z,v⟫ ∂μ)=⟪∫ z,g z ∂μ,v⟫ := by
  calc _ = ∫ z,⟪v,g z⟫ ∂μ := integral_congr_ae (.of_forall fun _ ↦ real_inner_comm ..)
       _ = _ := (integral_inner hg v).trans (real_inner_comm ..)

omit [MeasurableSpace E] [BorelSpace E] in
theorem centered_norm_sq {g : Z → E} (hg : Integrable g μ) (hsq : Integrable (fun z ↦ ‖g z‖^2) μ) :
    (∫ z,‖g z-(∫ u,g u ∂μ)‖^2 ∂μ)=(∫ z,‖g z‖^2 ∂μ)-‖∫ z,g z ∂μ‖^2 := by
  let v := ∫ z,g z ∂μ
  let U := fun z ↦ (2:ℝ)*⟪g z,v⟫
  have hu : Integrable U μ := (hg.inner_const v).const_mul 2
  have hi : Integrable (fun z ↦ ‖g z‖^2-2*⟪g z,v⟫) μ := hsq.sub hu
  simp_rw [norm_sub_sq_real]
  change ∫ z, (‖g z‖^2-2*⟪g z,v⟫)+‖v‖^2 ∂μ=_
  rw [integral_add hi (integrable_const _),integral_sub hsq (show Integrable (fun z ↦ 2*⟪g z,v⟫) μ from hu),integral_const_mul,
    mean_inner hg,real_inner_self_eq_norm_sq,integral_const,probReal_univ,one_smul]
  ring

theorem variance_le (hη : 0<η) {x : E} (hx : x∈H) :
    (∫ z,‖P.gr hη x z-(∫ u,P.gr hη x u ∂μ)‖^2 ∂μ)≤G^2 := by
  have hm := (P.gr_joint hη).comp ((measurable_const (a:=x)).prodMk measurable_id)
  have hbound z := pow_le_pow_left₀ (norm_nonneg _) (P.gr_bound hη hx z) 2
  have hi : Integrable (fun z ↦ ‖P.gr hη x z‖^2) μ := Integrable.of_bound
    ((hm.norm.pow_const (2:ℕ)).aestronglyMeasurable) (G^2) (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hbound z)
  rw [centered_norm_sq (P.gr_integrable hη x) hi]
  have h := integral_mono hi (integrable_const (G^2)) hbound
  rw [integral_const,probReal_univ,one_smul] at h
  exact (sub_le_self _ (sq_nonneg _)).trans h

end LastIterate.Exact.EnvelopeData
