module

public import LastIterate.Forecast.ConditionalPair

/-! First-half forecast moments and the random bound needed after the
conditional midpoint restart. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

@[expose] noncomputable def forecastCost (N j : ℕ) (v T : ℝ) : ℝ :=
  1+log ((N:ℝ)/j)+v+sqrt v*T

theorem forecastCost_basic {N j : ℕ} (hj : 0<j) (hN : j≤N) {v T : ℝ} (hv : 0≤v) (hT : 0≤T) :
    0≤forecastCost N j v T ∧ v≤forecastCost N j v T ∧ sqrt v*T≤forecastCost N j v T := by
  have hl := log_nonneg ((one_le_div (Nat.cast_pos.mpr hj)).mpr (Nat.cast_le.mpr hN) :
    1≤(N:ℝ)/j)
  dsimp [forecastCost]
  have hp := mul_nonneg (sqrt_nonneg v) hT
  constructor <;> [skip;constructor] <;> linarith

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.midpoint_moment_data
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {s j N : ℕ}
    (hj : 0<j) (hjN : j≤N) (hn : s+N≤n) {v : ℝ} (hv : 2≤v) :
    let e := scaledTracking o hη W s N
    let θ := fun w ↦ midpointSlope o hη N (W s w)
    let A := fun w ↦ forecastCost N j v (θ w)
    let T := fun w ↦ A w+2*sqrt v*e w
    (∀ w,0≤A w) ∧ (∀ w,0≤T w) ∧ Integrable (fun w ↦ (T w)^v) P ∧
      (P[fun w ↦ (T w)^v | run.filtration s] ≤ᵐ[P] fun w ↦ (96*A w)^v) ∧
      P[fun w ↦ (forecastVariation o hη W (s+N) s (N/2) w)^v | run.filtration s] ≤ᵐ[P]
        fun w ↦ (18432*A w)^v := by
  intro e θ A T
  have hv' : 0<v := by linarith
  have hN := hj.trans_le hjN
  obtain ⟨hθ,hθm,hθc⟩ := run.midpointSlope_data p o hη N (s := s) (by omega)
  have hA₀ w := (forecastCost_basic hj hjN hv'.le (hθ w)).1
  have hAv w := (forecastCost_basic hj hjN hv'.le (hθ w)).2.1
  have hAθ w := (forecastCost_basic hj hjN hv'.le (hθ w)).2.2
  have hAm : Measurable[run.filtration s] A := measurable_const.add (measurable_const.mul hθm)
  have hAc w : A w ≤ forecastCost N j v (sqrt N) := by
    dsimp [A,forecastCost,θ];gcongr;exact hθc w
  have hAi := integrable_bounded_rpow (hAm.mono (run.filtration.le s) le_rfl) hA₀
    (Filter.Eventually.of_forall hAc) hv'.le (P := P)
  have hAeq := condExp_of_stronglyMeasurable (run.filtration.le s) (hAm.pow_const v).stronglyMeasurable hAi
  obtain ⟨he₀,hem,_,hec⟩ := run.scaled_tracking_cond_moment p o hη hv (s := s) le_rfl hN hn
  have hecap : ∀ᵐ w ∂P, e w ≤ 2*n := (run.interval_error_data p o hη hN le_rfl hn).2.2.1
  obtain ⟨hI₁,hC₁⟩ := condExp_past_scaled_moment (run.filtration.le s) hθm hem hθ he₀ hθc hecap
    (by positivity) hv'.le hec
  obtain ⟨hI₂,hC₂⟩ := condExp_past_scaled_moment (R := fun _ : Ω ↦ sqrt v) (run.filtration.le s)
    measurable_const hem (fun _ ↦ sqrt_nonneg v) he₀ (fun _ ↦ le_rfl) hecap (by positivity) hv'.le hec
  have hTc : ∀ᵐ w ∂P, T w ≤ forecastCost N j v (sqrt N)+2*sqrt v*(2*n) :=
    hecap.mono (fun w hw ↦ add_le_add (hAc w) (mul_le_mul_of_nonneg_left hw (by positivity)))
  have hT₀ w : 0≤T w := add_nonneg (hA₀ w) (mul_nonneg (by positivity) (he₀ w))
  have hTm : Measurable T := (hAm.mono (run.filtration.le s) le_rfl).add (measurable_const.mul hem)
  refine ⟨hA₀,hT₀,integrable_bounded_rpow hTm hT₀ hTc hv'.le,?_,?_⟩
  · let B := fun w ↦ 32*A w
    have hA : P[fun w ↦ (A w)^v | run.filtration s] ≤ᵐ[P] fun w ↦ (B w)^v := by
      rw [hAeq]
      exact Filter.Eventually.of_forall (fun w ↦ rpow_le_rpow (hA₀ w)
        (le_mul_of_one_le_left (hA₀ w) (by norm_num)) hv'.le)
    have hZ := hC₂.trans (Filter.Eventually.of_forall (fun w ↦ rpow_le_rpow (by positivity)
      (show sqrt v*(32*sqrt v) ≤ B w by dsimp [B];nlinarith only [sq_sqrt hv'.le,hAv w]) hv'.le))
    have hp := condExp_two_majorants (by linarith : 1≤v) (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤2)
      (by norm_num) T A (fun w ↦ sqrt v*e w) B hTm hT₀ hA₀ (fun w ↦ mul_nonneg (sqrt_nonneg _) (he₀ w))
      (fun w ↦ mul_nonneg (by norm_num) (hA₀ w)) (fun w ↦ by dsimp [T]; ring_nf; rfl) hAi hI₂ hA hZ
    convert hp using 1
    ext w
    dsimp [B];ring_nf
  · obtain ⟨_,_,hI₃,hC₃⟩ := run.scaled_tracking_cond_moment p o hη (show 2≤2*v by linarith)
      (s := s) le_rfl hN hn
    let B := fun w ↦ 2048*A w
    have hsq : (fun w ↦ ((e w)^2)^v) = fun w ↦ (e w)^(2*v) := by
      funext w
      rw [rpow_mul (he₀ w),rpow_two]
    have hconst : (32*sqrt (2*v))^(2*v) = (2048*v)^v := by
      rw [rpow_mul (by positivity),rpow_two,mul_pow,sq_sqrt (by positivity)]
      congr 1
      ring
    change Integrable (fun w ↦ (e w)^(2*v)) P at hI₃
    change P[fun w ↦ (e w)^(2*v) | run.filtration s] ≤ᵐ[P] _ at hC₃
    rw [← hsq] at hI₃ hC₃
    rw [hconst] at hC₃
    have hZ := hC₃.trans (Filter.Eventually.of_forall fun w ↦
      rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (hAv w) (by norm_num : (0:ℝ)≤2048)) hv'.le)
    have hY := hC₁.trans (Filter.Eventually.of_forall (fun w ↦ rpow_le_rpow (mul_nonneg (hθ w) (by positivity))
      (show θ w*(32*sqrt v) ≤ B w by
        dsimp [B]
        have hh : sqrt v*θ w≤A w := hAθ w
        have hh' : 0≤A w := hA₀ w
        nlinarith only [hh,hh']) hv'.le))
    have hp := condExp_two_majorants (by linarith : 1≤v) (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)≤6)
      (by norm_num) (forecastVariation o hη W (s+N) s (N/2)) (fun w ↦ θ w*e w) (fun w ↦ (e w)^2) B
      (run.forecastVariation_measurable p o hη _ (by omega)) (forecastVariation_nonneg o hη W (s+N) s (N/2))
      (fun w ↦ mul_nonneg (hθ w) (he₀ w)) (fun w ↦ sq_nonneg _) (fun w ↦ mul_nonneg (by norm_num) (hA₀ w))
      (fun w ↦ by simpa [mul_assoc] using (forecast_midpoint_bounds o hη W s hN w).1) hI₁ hI₃ hY hZ
    convert hp using 1
    ext w
    dsimp [B];ring_nf

end LastIterate
