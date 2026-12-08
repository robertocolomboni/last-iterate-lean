module
public import LastIterate.Refined.EnvelopeUnits
public import LastIterate.Cross.PanelMotion

/-! The conditional second and fourth moment inputs to the recorded energy
theorem follow from the original midpoint dissipation estimate on each
opening event, without testing future variation or acceptance. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Filter Real Refinement Panel Cross
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem rowRadius_moment (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s N j : ℕ} (hj : 0<j) (hjN : 2*j≤N) (hn : s+N=n) {L : ℝ} (hL : 0≤L)
    (hjL : j≤largeLag N L) (I : Set Ω) (hstart : ∀w∈I,midpointSlope o hη N (W s w)≤L)
    {a : ℕ} (ha : 2≤a) :
    let R := rowRadius (scaleObjective o hη) (scaledPath η W) n j
    let Y w := R w/sqrt j
    Integrable (fun w ↦ (Y w)^a) P ∧ ∀ᵐ w ∂P,w∈I →
      P[fun v ↦ (Y v)^a | run.filtration s] w≤(4380000*sqrt a)^a := by
  intro R Y
  let X := scaledDiss o η W (n-j) j
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hroot := sqrt_pos.mpr hj'
  have he w : Y w = η⁻¹*panelMotion o η W (n-j) j w/sqrt j := by
    dsimp only [Y,R];rw [rescale_rowRadius o hη W n hj w]
  have hy : ∀w,0≤Y w := by
    intro w
    rw [he]
    apply div_nonneg _ hroot.le
    apply mul_nonneg (inv_nonneg.mpr hη.le)
    unfold panelMotion
    apply add_nonneg
    · refine (norm_nonneg _).trans (Finset.le_sup' (b := 0) (fun i ↦ ‖(W (n-j+i) w:Euc d)-W (n-j) w‖) ?_)
      exact Finset.mem_range.mpr (Nat.zero_lt_succ j)
    · rw [o.proxDisplacement_eq (mul_pos hj' hη)];positivity
  have hYm : Measurable Y := by
    rw [show Y=(fun w ↦ η⁻¹*panelMotion o η W (n-j) j w/sqrt j) from funext he]
    exact (measurable_const.mul ((panelMotion_measurable run o hη hj (by omega)).mono (run.filtration.le _) le_rfl)).div_const _
  have hYX w : Y w≤2*X w := by
    rw [he]
    let D := dissSize o η W (n-j) j w
    have h₁ : windowMotion W (n-j) j w≤D := le_max_right ..
    have h₂ : o.proxDisplacement (j*η) (W (n-j) w)≤D := (le_max_left ..).trans (le_max_left ..)
    change η⁻¹*(windowMotion W (n-j) j w+o.proxDisplacement (j*η) (W (n-j) w))/sqrt j ≤2*(D/(η*sqrt j))
    field_simp [hη,hroot]
    rw [mul_comm η (j:ℝ)]
    linarith only [h₁,h₂]
  obtain ⟨hx,hm,hcap⟩ := run.scaled_diss_data p o hη hj (show n-j+j≤n by omega)
  have hxi : Integrable (fun w ↦ (X w)^a) P := by
    simpa only [rpow_natCast] using integrable_bounded_rpow hm hx hcap (Nat.cast_nonneg a (α := ℝ))
  have hyi : Integrable (fun w ↦ (Y w)^a) P := by
    apply (hxi.const_mul (2^a)).mono' (hYm.pow_const a).aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_of_nonneg (pow_nonneg (hy w) a),← mul_pow]
    exact pow_le_pow_left₀ (hy w) (hYX w) a
  refine ⟨hyi,?_⟩
  have hmon := condExp_mono (m := run.filtration s) hyi (hxi.const_mul (2^a))
    (Eventually.of_forall (fun w ↦ (pow_le_pow_left₀ (hy w) (hYX w) a).trans_eq (mul_pow _ _ _)))
  have hfac := condExp_smul (μ := P) ((2:ℝ)^a) (fun w ↦ (X w)^a) (run.filtration s)
  have har : (2:ℝ)≤a := by exact_mod_cast ha
  have hmom := run.midcut_window p o hη hj (by omega : j≤N/2) hn har
  simp only [rpow_natCast] at hmom
  filter_upwards [hmon,hfac,hmom] with w hm' hf hmu
  intro hw
  change P[fun w ↦ 2^a*(X w)^a | run.filtration s] w=2^a*P[fun w ↦ (X w)^a | run.filtration s] w at hf
  change _ ≤ P[fun w ↦ 2^a*(X w)^a | run.filtration s] w at hm'
  rw [hf] at hm'
  have hd := damped_slope (by omega : 0<N) hjL hL (hstart w hw)
  have hsr : 1≤sqrt a := by simpa using sqrt_le_sqrt (show (1:ℝ)≤a by linarith)
  have hσ : 0≤midpointSlope o hη N (W s w) := mul_nonneg (sqrt_nonneg _) Metric.infDist_nonneg
  have hpow : (730000*(sqrt a+(2*(j:ℝ)/N)^lookBeta*midpointSlope o hη N (W s w)))^a≤(2190000*sqrt a)^a :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hd,hsr]) _
  refine hm'.trans ((mul_le_mul_of_nonneg_left (hmu.trans hpow) (by positivity : 0≤(2:ℝ)^a)).trans_eq ?_)
  rw [← mul_pow];congr 1;ring

theorem rowRadius_energy_inputs (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s N j : ℕ} (hj : 0<j) (hjN : 2*j≤N) (hn : s+N=n) {L : ℝ} (hL : 0≤L)
    (hjL : j≤largeLag N L) (I : Set Ω) (hstart : ∀w∈I,midpointSlope o hη N (W s w)≤L) :
    let R := rowRadius (scaleObjective o hη) (scaledPath η W) n j
    Integrable (fun v ↦ R v^2) P ∧ Integrable (fun v ↦ R v^4/(j:ℝ)^2) P ∧
      ∀ᵐ w ∂P,w∈I → P[fun v ↦ R v^2 | run.filtration s] w≤(4380000*sqrt 2)^2*j ∧
        P[fun v ↦ R v^4/(j:ℝ)^2 | run.filtration s] w≤(4380000*sqrt 4)^4 := by
  intro R
  let Y (w : Ω) := R w/sqrt j
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hjr := sqrt_pos.mpr hj'
  have e₂ : (fun w ↦ (R w)^2)=(j:ℝ) • (fun w ↦ (Y w)^2) := by
    ext w
    change R w^2=(j:ℝ)*(R w/sqrt j)^2
    rw [div_pow,sq_sqrt hj'.le];field_simp
  have e₄ : (fun w ↦ (R w)^4/(j:ℝ)^2)=(fun w ↦ (Y w)^4) := by
    ext w
    change R w^4/(j:ℝ)^2=(R w/sqrt j)^4
    rw [div_pow,show sqrt (j:ℝ)^4=(j:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hj'.le]]
  obtain ⟨hi,hm⟩ := rowRadius_moment run p o hη hj hjN hn hL hjL I hstart (a := 2) le_rfl
  obtain ⟨hi',hm'⟩ := rowRadius_moment run p o hη hj hjN hn hL hjL I hstart (a := 4) (by decide)
  rw [e₂,e₄]
  refine ⟨hi.smul _,hi',?_⟩
  have hfac := condExp_smul (μ := P) (j:ℝ) (fun w ↦ Y w^2) (run.filtration s)
  filter_upwards [hfac,hm,hm'] with w hw hw₂ hw₄
  intro hI
  refine ⟨?_,hw₄ hI⟩
  rw [hw]
  change (j:ℝ)*_≤_
  rw [mul_comm ((4380000*sqrt 2)^2)]
  exact mul_le_mul_of_nonneg_left (hw₂ hI) hj'.le

end LastIterate.Refined
