module
public import LastIterate.Spectral.BallRestart
public import LastIterate.Refined.EnvelopeUnits

/-! Rescaling the actual loss without centering, so even individual Moreau
values (not merely their differences) restore exactly. -/
@[expose] public section
namespace LastIterate.Spectral.Ball
open Set Metric MeasureTheory ProbabilityTheory Filter Refinement
variable {d k : ℕ} {Z : Type*} [mZ : MeasurableSpace Z] {μ : Measure Z}
    {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {a η : ℝ}

noncomputable def lossUnits (a : ℝ) (loss : Euc d → Z → ℝ) (x : Euc d) (z : Z) := a⁻¹*loss (a • x) z
theorem risk_units (a : ℝ) (loss : Euc d → Z → ℝ) (μ : Measure Z) :
    populationRisk μ (lossUnits a loss)=scaleRisk a (populationRisk μ loss) := by
  funext x
  exact integral_const_mul _ _

theorem loss_units (p : PopulationLossOn H μ loss 1) (ha : 0<a) :
    PopulationLossOn (scaleDomain a H) μ (lossUnits a loss) 1 := by
  let push (y : scaleDomain a H) : H := ⟨a • (y:Euc d),y.2⟩
  have hpush : Measurable push := ((continuous_const_smul a).comp continuous_subtype_val).measurable.subtype_mk
  have hlin (x y : Euc d) (r s : ℝ) : a • (r • x+s • y)=r • (a • x)+s • (a • y) := by
    simp [smul_add,smul_comm a]
  refine ⟨measurable_const.mul (p.joint_measurable.comp ((hpush.comp measurable_fst).prodMk measurable_snd)),?_,?_,?_⟩
  · intro z
    refine ⟨?_,?_⟩
    · intro x hx y hy r s hr hs hrs
      change a • (r • x+s • y)∈H
      rw [hlin];exact (p.sample_convex z).1 hx hy hr hs hrs
    · intro x hx y hy r s hr hs hrs
      have he := mul_le_mul_of_nonneg_left ((p.sample_convex z).2 hx hy hr hs hrs) (inv_nonneg.mpr ha.le)
      change a⁻¹*loss (a • (r • x+s • y)) z≤r*(a⁻¹*loss (a • x) z)+s*(a⁻¹*loss (a • y) z)
      rw [hlin]
      simpa [smul_eq_mul,mul_add,mul_left_comm] using he
  · intro x hx y hy z
    change |a⁻¹*loss (a • x) z-a⁻¹*loss (a • y) z|≤_
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr ha),← div_eq_inv_mul,div_le_iff₀ ha]
    simpa [← smul_sub,norm_smul,Real.norm_of_nonneg ha.le,mul_comm] using p.sample_lipschitz _ hx _ hy z
  · obtain ⟨u,hu,hi⟩ := p.anchor
    exact ⟨a⁻¹ • u,by simpa [scaleDomain,smul_smul,ha.ne'] using hu,
      by change Integrable (fun z ↦ a⁻¹*loss (a • (a⁻¹ • u)) z) μ
         simpa [smul_smul,ha.ne'] using hi.const_mul a⁻¹⟩

omit mZ in
theorem scale_steps {X : ℕ → Euc d} {samples : ℕ → Z} (ha : 0<a)
    (hs : HasSteps H X (fun i x ↦ loss x (samples i)) η 1 k) :
    HasSteps (scaleDomain a H) (fun i ↦ a⁻¹ • X i)
      (fun i x ↦ lossUnits a loss x (samples i)) (η/a) 1 k := by
  intro i hi u hu
  have h := hs i hi (a • u) hu
  have hn (x : Euc d) : ‖a⁻¹ • x-u‖=a⁻¹*‖x-a • u‖ := by
    have e : a⁻¹ • (x-a • u)=a⁻¹ • x-u := by simp [smul_sub,smul_smul,ha.ne']
    rw [← e,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  change 2*(η/a)*(a⁻¹*loss (a • (a⁻¹ • X i)) (samples i)-a⁻¹*loss (a • u) (samples i)) ≤
    ‖a⁻¹ • X i-u‖^2-‖a⁻¹ • X (i+1)-u‖^2+(η/a)^2*1^2
  rw [hn,hn,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  field_simp [ha.ne']
  nlinarith only [h]

theorem normalized_ball {R : ℝ} (hH : IsClosed H) (ha : 0<a) (hb : R+2*k*η≤a) :
    IsCompact (scaleDomain a (domain H R η k)) ∧
      ∀ x∈scaleDomain a (domain H R η k),∀ y∈scaleDomain a (domain H R η k), ‖x-y‖≤2 := by
  let K := scaleDomain a (domain H R η k)
  have hk : IsClosed K := (hH.inter isClosed_closedBall).preimage (continuous_const_smul a)
  have hnorm (x : Euc d) (hx : x∈K) : ‖x‖≤1 := by
    have hh := hx.2
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ha.le] at hh
    exact (mul_le_mul_iff_right₀ ha).mp ((hh.trans hb).trans_eq (mul_one a).symm)
  have hsub : K⊆closedBall 0 1 := fun x hx ↦ by simpa [mem_closedBall] using hnorm x hx
  refine ⟨(isCompact_closedBall (0:Euc d) 1).of_isClosed_subset hk hsub,?_⟩
  intro x hx y hy
  linarith only [norm_sub_le x y,hnorm x hx,hnorm y hy]

theorem restored_value {F : Euc d → ℝ} (o : ProxObjective H F) (ha : 0<a) {t : ℝ} (ht : 0<t) (x : Euc d) :
    envelopeAt (scaleObjective o ha) (a⁻¹ • x) (t/a)=a⁻¹*envelopeAt o x t := by
  have h := Refined.rescale_envelope o ha (div_pos ht ha) x
  simpa only [div_mul_cancel₀ t ha.ne',envelopeAt,dite_eq_left ht] using h

end LastIterate.Spectral.Ball
