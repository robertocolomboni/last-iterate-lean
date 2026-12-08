module
public import LastIterate.Refinement.EnergyRows
/-! The normalized objective is truly one-Lipschitz, and the global
fourth-moment integrability side condition is automatic on the finite
actual path, not an extra premise imposed on the stopping protocol. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem scaled_population_lip (p : PopulationLossOn H μ loss 1) (hη : 0<η) :
    ∀ x∈scaleDomain η H,∀ y∈scaleDomain η H,|scaleRisk η (populationRisk μ loss) x-scaleRisk η (populationRisk μ loss) y|≤‖x-y‖ := by
  intro x hx y hy
  have h := p.abs_risk_sub_le (show η • x∈H from hx) (show η • y∈H from hy)
  simp only [one_mul,←smul_sub,norm_smul,Real.norm_of_nonneg hη.le] at h
  rw [scaleRisk,scaleRisk,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hη)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hη.le)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ hη.ne',one_mul])

theorem radius_fourth_integrable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss))
    {j : ℕ} (hj : 0<j) (hn : j≤n) :
    let X := scaledPath η W
    let o := scaleObjective o₀ hη
    Integrable (fun w ↦ (rowRadius o X n j w)^4/(j:ℝ)^2) P := by
  intro X o
  have hX i (hi : i≤n) := scaledPath_memLp run hη hi
  have hm i (hi : i≤n) : Measurable (X i) :=
    (measurable_subtype_coe.comp ((run.adapted i hi).mono (run.filtration.le _) le_rfl)).const_smul η⁻¹
  have hrad := rowRadius_memLp o X hm hX hj hn
  have hpos : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hmem w i : X i w∈scaleDomain η H := by simp [X,scaledPath,scaleDomain,smul_smul,hη.ne']
  have hprox w := prox_cap o (scaled_population_lip p hη) hpos (hmem w (n-j))
  have hme : AEStronglyMeasurable (fun w ↦ (rowRadius o X n j w)^4/(j:ℝ)^2) P := by
    simpa only [div_eq_mul_inv,Pi.pow_apply] using (hrad.aestronglyMeasurable.pow 4).mul_const ((j:ℝ)^2)⁻¹
  apply (integrable_const ((3*(n:ℝ))^4/(j:ℝ)^2)).mono' hme
  filter_upwards [run.steps] with w hsteps
  have hdist i (hi : i≤n) : ‖X i w-X 0 w‖≤(i:ℝ) := by
    have hh := hsteps.from_start hη.le (by norm_num) (fun i _ ↦ (W i w).2) hi
    simp only [mul_one] at hh
    change ‖η⁻¹ • (W i w:Euc d)-η⁻¹ • (W 0 w:Euc d)‖≤(i:ℝ)
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hη.le)).trans_eq (by field_simp)
  let D := lagDiameter X n j w
  have hD : D≤2*(n:ℝ) := by
    apply Finset.sup'_le; intro t ht
    have ht' := mem_range.mp ht
    let a := n-j
    have ha : a≤n := Nat.sub_le ..
    have h₁ : a+t≤n := by dsimp [a]; omega
    have hh := norm_sub_le_norm_sub_add_norm_sub (X (a+t) w) (X 0 w) (X a w)
    rw [norm_sub_rev (X 0 w) (X a w)] at hh
    have ha₁ : (a:ℝ)≤n := by exact_mod_cast ha
    have ha₂ : ((a+t:ℕ):ℝ)≤n := by exact_mod_cast h₁
    exact hh.trans ((add_le_add (hdist _ h₁) (hdist _ ha)).trans (by linarith only [ha₁,ha₂]))
  have hR : rowRadius o X n j w≤3*(n:ℝ) := by
    change D+o.proxDisplacement j (X (n-j) w)≤_
    linarith only [hD,hprox w,(Nat.cast_le.mpr hn : (j:ℝ)≤n)]
  have hnon : 0≤rowRadius o X n j w := by
    apply add_nonneg ((norm_nonneg _).trans (lagDiameter_spec X n j w (Nat.zero_le j)))
    rw [o.proxDisplacement_eq hpos]; positivity
  rw [Real.norm_of_nonneg (by positivity : 0≤(rowRadius o X n j w)^4/(j:ℝ)^2)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnon hR 4) (sq_nonneg _)
end LastIterate.Refinement
