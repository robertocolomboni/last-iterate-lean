module
public import LastIterate.Spectral.WindowWeights
public import LastIterate.Panel.LocalWindows
/-! Radius moments conditional on the true spectral aperture at the
initial history, including m=1. Directly applies orbit dissipation with
horizon h and terminal date s+h, not the later unused date s+h+l. -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement Refined Panel
open scoped BigOperators Classical
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem shrunk_moment (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s h k m j a : ℕ}
    (hh : 0<h) (hhk : h≤k) (hkh : k≤2*h) (hn : s+h≤n) (hm : m≤h) (hj : 0<j) (hjm : j≤m) (ha : 2≤a) :
    let R := rowRadius (scaleObjective o hη) (scaledPath η W) (s+h) j
    let Y w := R w/sqrt j
    ∀ᵐ w ∂P,shrink h (severity o η W s k w)=m → P[fun u ↦ Y u^a | run.filtration s] w≤(30400*sqrt a)^a := by
  intro R Y
  let u := s+h-j
  let D := scaledDiss o η W u j
  have hju : u+j≤n := by dsimp [u];omega
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hroot := sqrt_pos.mpr hj'
  have eq w : Y w=η⁻¹*panelMotion o η W u j w/sqrt j := by dsimp only [Y,R]; rw [rescale_rowRadius o hη W _ hj]
  have hYm : Measurable Y := by
    rw [funext eq]
    exact (measurable_const.mul ((panelMotion_measurable run o hη hj hju).mono (run.filtration.le _) le_rfl)).div_const _
  have hY w : 0≤Y w := by
    rw [eq]; apply div_nonneg (mul_nonneg (inv_nonneg.mpr hη.le) _) hroot.le
    unfold panelMotion
    apply add_nonneg
    · exact (norm_nonneg _).trans (Finset.le_sup' (b:=0) (fun i ↦ ‖(W (u+i) w:Euc d)-W u w‖) (mem_range.mpr (Nat.zero_lt_succ j)))
    · rw [o.proxDisplacement_eq (mul_pos hj' hη)]; positivity
  have hYD w : Y w≤2*D w := by
    rw [eq]; let B := dissSize o η W u j w
    have h₁ : windowMotion W u j w≤B := le_max_right ..
    have h₂ : o.proxDisplacement (j*η) (W u w)≤B := (le_max_left ..).trans (le_max_left ..)
    change η⁻¹*(windowMotion W u j w+o.proxDisplacement (j*η) (W u w))/sqrt j≤2*(B/(η*sqrt j))
    field_simp [hη,hroot]; rw [mul_comm η (j:ℝ)];linarith only [h₁,h₂]
  obtain ⟨hD,hDm,hcap⟩ := run.scaled_diss_data p o hη hj hju
  have hiD : Integrable (fun w ↦ D w^a) P := by
    simpa only [rpow_natCast] using integrable_bounded_rpow hDm hD hcap (Nat.cast_nonneg a (α:=ℝ))
  have hiY : Integrable (fun w ↦ Y w^a) P := (hiD.const_mul (2^a)).mono' (hYm.pow_const a).aestronglyMeasurable
    (.of_forall fun w ↦ by rw [Real.norm_of_nonneg (pow_nonneg (hY w) _)]; exact (pow_le_pow_left₀ (hY w) (hYD w) a).trans_eq (mul_pow ..))
  have hsr : sqrt 2≤sqrt (a:ℝ) := sqrt_le_sqrt (by exact_mod_cast ha)
  by_cases je : j=1
  · subst j
    have hu : u+1=s+h := by dsimp [u];omega
    have hone := one_radius run p o hη (u:=u) (by omega)
    rw [hu] at hone
    have hdom : (fun w ↦ Y w^a) ≤ᵐ[P] fun _ ↦ (30400*sqrt (a:ℝ))^a := by
      filter_upwards [hone] with w hw; apply pow_le_pow_left₀ (hY w)
      change rowRadius _ _ _ 1 w/sqrt (1:ℕ)≤_; rw [Nat.cast_one,sqrt_one,div_one]
      exact hw.trans (by nlinarith only [hsr,Real.one_le_sqrt.mpr (by norm_num : (1:ℝ)≤2)])
    have he := condExp_mono (m:=run.filtration s) hiY (integrable_const _) hdom
    rw [condExp_const (run.filtration.le s)] at he
    exact he.mono fun w hh _ ↦ hh
  have har : (2:ℝ)≤a := by exact_mod_cast ha
  have had := run.diss_scaled_window p o hη hj (hjm.trans hm) hn har
  rw [show s+(h-j)=u by dsimp [u];omega] at had
  simp only [rpow_natCast] at had
  have hmon := condExp_mono (m:=run.filtration s) hiY (hiD.smul (2^a:ℝ))
    (.of_forall fun w ↦ (pow_le_pow_left₀ (hY w) (hYD w) a).trans_eq (mul_pow ..))
  have hcoeff : 0≤((j:ℝ)/h)^lookBeta := rpow_nonneg (by positivity) _
  filter_upwards [hmon,had,condExp_smul (μ:=P) (2^a:ℝ) (fun u ↦ D u^a) (run.filtration s)] with w hb hd he
  intro hcell
  rw [he,Pi.smul_apply,smul_eq_mul] at hb
  have hA : 0≤severity o η W s k w := by rw [severity_sq];positivity
  have hgeo := shrink_geom hA hh
  have hdamp := hgeo.2.2.2 (by rw [hcell];omega) j (hcell ▸ hjm)
  have hap := mul_le_mul_of_nonneg_left (entry_damping o hη hh hhk hkh W s w) hcoeff
  have hd1 : ((j:ℝ)/h)^lookBeta*scaledResidual o η h (W s w)≤sqrt 2 := by
    refine hap.trans ?_; linarith only [mul_le_mul_of_nonneg_left hdamp (sqrt_nonneg 2)]
  have ha₀ : 0≤scaledResidual o η h (W s w) := by dsimp [scaledResidual];rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hh) hη)];positivity
  have heq : (2:ℝ)^a*(7600*(sqrt a+((j:ℝ)/h)^lookBeta*scaledResidual o η h (W s w)))^a =
      (2*(7600*(sqrt a+((j:ℝ)/h)^lookBeta*scaledResidual o η h (W s w))))^a := (mul_pow ..).symm
  refine hb.trans ((mul_le_mul_of_nonneg_left hd (by positivity : 0≤(2:ℝ)^a)).trans (heq.le.trans ?_))
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hd1,hsr]) a
theorem shrunk_inputs (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s h k m j : ℕ}
    (hh : 0<h) (hhk : h≤k) (hkh : k≤2*h) (hn : s+h≤n) (hm : m≤h) (hj : 0<j) (hjm : j≤m) :
    let R := rowRadius (scaleObjective o hη) (scaledPath η W) (s+h) j
    ∀ᵐ w ∂P,shrink h (severity o η W s k w)=m →
      P[fun u ↦ R u^2 | run.filtration s] w≤(30400*sqrt 2)^2*j ∧
      P[fun u ↦ R u^4/(j:ℝ)^2 | run.filtration s] w≤(30400*sqrt 4)^4 := by
  intro R
  let Y w := R w/sqrt j
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have e₂ : (fun w ↦ (R w)^2)=(j:ℝ) • (fun w ↦ (Y w)^2) := by
    ext w; change R w^2=(j:ℝ)*(R w/sqrt j)^2; rw [div_pow,sq_sqrt hj'.le]; field_simp
  have e₄ : (fun w ↦ (R w)^4/(j:ℝ)^2)=(fun w ↦ (Y w)^4) := by
    ext w;change R w^4/(j:ℝ)^2=(R w/sqrt j)^4
    rw [div_pow,show sqrt (j:ℝ)^4=(j:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hj'.le]]
  rw [e₂,e₄]
  have h₂ := shrunk_moment run p o hη hh hhk hkh hn hm hj hjm (a:=2) le_rfl
  have h₄ := shrunk_moment run p o hη hh hhk hkh hn hm hj hjm (a:=4) (by decide)
  filter_upwards [h₂,h₄,condExp_smul (μ:=P) (j:ℝ) (fun w ↦ (Y w)^2) (run.filtration s)] with w h₂ h₄ he
  intro hc; refine ⟨?_,h₄ hc⟩
  rw [he,Pi.smul_apply,smul_eq_mul,mul_comm (((30400:ℝ)*sqrt 2)^2)]
  exact mul_le_mul_of_nonneg_left (h₂ hc) hj'.le
end LastIterate.Spectral
