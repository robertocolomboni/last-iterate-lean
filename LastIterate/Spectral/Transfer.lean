module
public import LastIterate.Spectral.WindowWeights
/-! The future severity at lag j is a component of orbit dissipation
with virtual terminal s+v. The extended learner will be needed when
the original horizon does not reach that terminal. -/
public section
namespace LastIterate.Spectral
open Real Set MeasureTheory Filter ProbabilityTheory Refinement
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] def transferC : ℝ := 4*7600^2

theorem transfer_in_horizon (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s v j : ℕ} (hj : 0<j) (hjv : j≤v) (hn : s+v≤n) :
    ∀ᵐ w ∂P,P[severity o η W (s+(v-j)) j | run.filtration s] w ≤ transferC*(1+severity o η W s v w) := by
  let u := s+(v-j)
  let D := scaledDiss o η W u j
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hv' : 0<(v:ℝ) := Nat.cast_pos.mpr (hj.trans_le hjv)
  have hu : u+j≤n := by dsimp [u];omega
  obtain ⟨hD,hDm,hcap⟩ := run.scaled_diss_data p o hη hj hu
  have hD₂ : Integrable (fun w ↦ D w^2) P := by
    simpa only [rpow_ofNat] using integrable_bounded_rpow hDm hD hcap (by norm_num : (0:ℝ)≤2)
  have hold (a : ℕ) (ha : 0<(a:ℝ)) (x : H) : 0≤scaledResidual o η a x := by
    unfold scaledResidual;rw [o.proxDisplacement_eq (mul_pos ha hη)];positivity
  have hmon := condExp_mono (m:=run.filtration s) (severity_integrable run p o hη (show u≤n by omega) hj)
    hD₂ (Eventually.of_forall fun w ↦ show severity o η W u j w≤D w^2 by
      rw [severity_sq];apply pow_le_pow_left₀ (hold j hj' _) _ 2
      exact div_le_div_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) (by positivity))
  have hh := run.diss_scaled_window p o hη hj hjv hn (le_refl (2:ℝ))
  have hc := rpow_le_one (div_nonneg hj'.le hv'.le) ((div_le_one hv').mpr (Nat.cast_le.mpr hjv)) lookBeta_pos.le
  have hc₀ := rpow_nonneg (div_nonneg hj'.le hv'.le) lookBeta
  simp only [rpow_ofNat] at hh
  filter_upwards [hmon,hh] with w hb he
  rw [severity_sq]
  have hR := hold v hv' (W s w)
  let r := scaledResidual o η v (W s w)
  have him : ((j:ℝ)/v)^lookBeta*r ≤ r := (mul_le_mul_of_nonneg_right hc hR).trans_eq (one_mul r)
  have hz : (7600*(sqrt 2+((j:ℝ)/v)^lookBeta*r))^2 ≤(7600*(sqrt 2+r))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [him]) 2
  have h₂ := sq_sqrt (by norm_num : (0:ℝ)≤2)
  exact hb.trans (he.trans (hz.trans (by change _≤4*7600^2*(1+r^2);nlinarith only [sq_nonneg (sqrt 2-r),h₂,sq_nonneg r])))
end LastIterate.Spectral
