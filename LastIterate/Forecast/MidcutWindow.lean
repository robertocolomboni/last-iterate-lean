module

public import LastIterate.Forecast.ScaledDiss

/-! Restart dissipation at the midpoint, with conditional rather than
pointwise control of the tracking error. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.midcut_window
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s N j : ℕ}
    (hj : 0<j) (hjN : j≤N/2) (hn : s+N=n) {v : ℝ} (hv : 2≤v) :
    P[fun w ↦ (scaledDiss o η W (n-j) j w)^v | run.filtration s] ≤ᵐ[P] fun w ↦
      (730000*(sqrt v+(2*(j:ℝ)/N)^lookBeta*midpointSlope o hη N (W s w)))^v := by
  let h := N/2
  let k := N-h
  let u := s+h
  let b := ((j:ℝ)/k)^lookBeta
  let γ := (2*(j:ℝ)/N)^lookBeta
  let θ := fun w ↦ midpointSlope o hη N (W s w)
  let e := scaledTracking o hη W s N
  let A := fun w ↦ sqrt v+γ*θ w
  let T := fun w ↦ A w+2*e w
  have hv' : 0<v := by linarith
  have hN : 0<N := by omega
  have hjk : j≤k := by dsimp [h,k];omega
  have hk := hj.trans_le hjk
  have hu : u+k=n := by dsimp [u,k,h];omega
  have hN' : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hb₀ : 0≤b := rpow_nonneg (by positivity) _
  have hγ₀ : 0≤γ := rpow_nonneg (by positivity) _
  have hγ : γ≤1 := rpow_le_one (by positivity) ((div_le_one hN').mpr
    (by exact_mod_cast (show 2*j≤N by omega))) lookBeta_pos.le
  have hb : b≤γ := by
    apply rpow_le_rpow (by positivity) _ lookBeta_pos.le
    apply (div_le_div_iff₀ hk' hN').mpr
    have hnk : (N:ℝ)≤2*k := by exact_mod_cast (show N≤2*k by dsimp [h,k];omega)
    nlinarith only [mul_le_mul_of_nonneg_left hnk (Nat.cast_nonneg j : 0≤(j:ℝ))]
  obtain ⟨hθ₀,hθm,hθc⟩ := run.midpointSlope_data p o hη N (s := s) (by omega)
  obtain ⟨he₀,hem,hei,hec⟩ := run.scaled_tracking_cond_moment p o hη hv (s := s) le_rfl hN hn.le
  have hAc w : A w≤sqrt v+γ*sqrt N :=
    add_le_add_right (mul_le_mul_of_nonneg_left (hθc w) hγ₀) (sqrt v)
  have hA₀ w : 0≤A w := add_nonneg (sqrt_nonneg _) (mul_nonneg hγ₀ (hθ₀ w))
  have hA1 w : sqrt v≤A w := le_add_of_nonneg_right (mul_nonneg hγ₀ (hθ₀ w))
  have hAm : Measurable[run.filtration s] A := measurable_const.add (measurable_const.mul hθm)
  have hAma := hAm.mono (run.filtration.le s) le_rfl
  have hAi := integrable_bounded_rpow hAma hA₀ (Filter.Eventually.of_forall hAc) hv'.le (P := P)
  have hTm : Measurable T := hAma.add (measurable_const.mul hem)
  have hT₀ w : 0≤T w := add_nonneg (hA₀ w) (mul_nonneg (by norm_num) (he₀ w))
  have hecap : ∀ᵐ w ∂P, e w≤2*n := (run.interval_error_data p o hη hN le_rfl hn.le).2.2.1
  have hTc : ∀ᵐ w ∂P, T w≤sqrt v+γ*sqrt N+2*(2*n) := hecap.mono (fun w hw ↦
    add_le_add (hAc w) (mul_le_mul_of_nonneg_left hw (by norm_num)))
  have hTi := integrable_bounded_rpow hTm hT₀ hTc hv'.le
  have hY : P[fun w ↦ (A w)^v | run.filtration s] ≤ᵐ[P] fun w ↦ (32*A w)^v := by
    rw [condExp_of_stronglyMeasurable (run.filtration.le s) (hAm.pow_const v).stronglyMeasurable hAi]
    exact Filter.Eventually.of_forall (fun w ↦ rpow_le_rpow (hA₀ w)
      (le_mul_of_one_le_left (hA₀ w) (by norm_num)) hv'.le)
  have hZ := hec.trans (Filter.Eventually.of_forall fun w ↦ rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (hA1 w) (by norm_num : (0:ℝ)≤32)) hv'.le)
  have hT := condExp_two_majorants (by linarith : 1≤v) (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤2)
    (by norm_num) T A e (fun w ↦ 32*A w) hTm hT₀ hA₀ he₀ (fun w ↦ mul_nonneg (by norm_num) (hA₀ w))
    (fun w ↦ by simp [T]) hAi hei hY hZ
  have hd := run.diss_scaled_window p o hη hj hjk hu.le hv
  rw [show u+(k-j)=n-j by omega] at hd
  have hlocal : P[fun w ↦ (scaledDiss o η W (n-j) j w)^v | run.filtration u] ≤ᵐ[P]
      fun w ↦ (7600*T w)^v := by
    refine hd.trans (Filter.Eventually.of_forall fun w ↦ ?_)
    have hr : 0≤scaledResidual o η k (W u w) := by
      dsimp [scaledResidual];rw [o.proxDisplacement_eq (mul_pos hk' hη)];positivity
    have hmid : scaledResidual o η k (W u w) ≤ θ w+2*e w := (forecast_midpoint_bounds o hη W s hN w).2
    change (7600*(sqrt v+b*scaledResidual o η k (W u w)))^v ≤ (7600*T w)^v
    apply rpow_le_rpow (by positivity) _ hv'.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change sqrt v+b*scaledResidual o η k (W u w)≤sqrt v+γ*θ w+2*e w
    nlinarith only [mul_le_mul_of_nonneg_left hmid hb₀,mul_le_mul_of_nonneg_right hb (hθ₀ w),
      mul_le_mul_of_nonneg_right (hb.trans hγ) (he₀ w)]
  have hh := condExp_restart_power (by norm_num : (0:ℝ)≤7600) (run.filtration.mono (Nat.le_add_right s h))
    (run.filtration.le u) hT₀ (fun w ↦ mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hA₀ w))) hTi hlocal hT
  filter_upwards [hh] with w hw
  refine hw.trans (rpow_le_rpow ?_ ?_ hv'.le)
  · positivity [hA₀ w]
  · change 7600*((1+2)*(32*A w)) ≤ 730000*A w
    linarith only [hA₀ w]

end LastIterate
