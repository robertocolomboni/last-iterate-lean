module
public import LastIterate.Refinement.RunGrids
public import LastIterate.Refinement.LowerRow
/-! The original finite experiment supplies one simultaneous support event
on the truly rescaled domain and a proper rescaled population objective. -/
public section
namespace LastIterate.Refinement
open Set MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
variable {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ}
@[expose] def scaleDomain (η : ℝ) (H : Set (Euc d)) : Set (Euc d) := {u | η • u∈H}
@[expose] noncomputable def scaleRisk (η : ℝ) (F : Euc d → ℝ) (u : Euc d) : ℝ := η⁻¹*F (η • u)

theorem scaleObjective (o : ProxObjective H F) {η : ℝ} (hη : 0<η) :
    ProxObjective (scaleDomain η H) (scaleRisk η F) := by
  obtain ⟨a,ha⟩ := o.nonempty
  have hlin (x y : Euc d) (r s : ℝ) : η • (r • x+s • y)=r • (η • x)+s • (η • y) := by
    simp [smul_add,smul_comm η]
  obtain ⟨G,hG⟩ := o.lipschitz
  refine ⟨⟨η⁻¹ • a,by simpa [scaleDomain,smul_smul,hη.ne'] using ha⟩,
    o.closed.preimage (continuous_const_smul η),⟨?_,?_⟩,G,?_⟩
  · intro x hx y hy r s hr hs hrs
    change η • (r • x+s • y)∈H
    rw [hlin]; exact o.convex.1 hx hy hr hs hrs
  · intro x hx y hy r s hr hs hrs
    have h := o.convex.2 hx hy hr hs hrs
    simp only [scaleRisk,hlin,smul_eq_mul]
    have he := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hη.le)
    change η⁻¹*F (r • (η • x)+s • (η • y))≤r*(η⁻¹*F (η • x))+s*(η⁻¹*F (η • y))
    simpa [mul_add,mul_left_comm] using he
  · apply lipschitzOnWith_iff_dist_le_mul.mpr; intro x hx y hy
    have h := hG.dist_le_mul _ hx _ hy
    simp only [dist_eq_norm] at h ⊢
    change |η⁻¹*F (η • x)-η⁻¹*F (η • y)|≤_
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hη)]
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hη.le] at h
    rw [← div_eq_inv_mul,div_le_iff₀ hη]
    simpa [Real.norm_eq_abs,mul_comm,mul_left_comm,mul_assoc] using h

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Z} [IsProbabilityMeasure μ] {loss : Euc d → Z → ℝ} {η : ℝ} {n : ℕ}
  {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem normalized_common_support (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P) :
    let G := recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec
    let X := scaledPath η W
    let f := scaleRisk η (populationRisk μ loss)
    ∀ᵐ w ∂P,∀ i : Fin n,‖X i.val w-X (i.val+1) w‖≤1 ∧ ∀ v∈scaleDomain η H,
      f (X i.val w)+⟪P[motionStep X i.val | G i.val] w,v-X i.val w⟫-1/2≤f v := by
  intro G X f
  let := mΩ
  apply ae_all_iff.mpr; intro i
  filter_upwards [(augmented_mean_support run p hη i rec hU hr hind).2] with w h
  have hm : motionStep X i.val = runVelocity η W i.val := scaled_motion_eq ..
  refine ⟨by simpa only [← hm,motionStep,Pi.sub_apply] using h.1,?_⟩
  intro v hv
  let a := (W i.val w:Euc d)
  have hsa : η • X i.val w=a := by simp [X,scaledPath,smul_smul,hη.ne',a]
  have hu := h.2 ⟨η • v,hv⟩
  change populationRisk μ loss a+⟪P[runVelocity η W i.val | G i.val] w,η • v-a⟫-η/2 ≤ populationRisk μ loss (η • v) at hu
  rw [← hsa,← smul_sub,real_inner_smul_right] at hu
  rw [hm]
  change η⁻¹*populationRisk μ loss (η • X i.val w)+_ - _ ≤ η⁻¹*populationRisk μ loss (η • v)
  rw [← div_eq_inv_mul,← div_eq_inv_mul]
  apply (le_div_iff₀ hη).mpr
  field_simp at hu ⊢
  linarith only [hu]
end LastIterate.Refinement
