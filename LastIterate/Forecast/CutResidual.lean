module

public import LastIterate.Forecast.ScaledDiss

/-! The residual controlled by orbit:diss in the normalized bounded domain,
before applying the forecast change bound to the last k updates. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def cutoffCost (η v : ℝ) (k n : ℕ) : ℝ :=
  1+log k+v+sqrt v*((k:ℝ)/n)^lookBeta*(2/(η*sqrt n))

theorem FiniteSampleRun.cut_residual_moment
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {k : ℕ} (hk : 0<k) (hkn : k≤n)
    (hdiam : ∀ x ∈ H, ∀ y ∈ H, ‖x-y‖ ≤ 2) {v : ℝ} (hv : 2≤v) :
    let R := fun w ↦ scaledResidual o η k (W (n-k) w)
    let T := fun w ↦ 1+log k+v+sqrt v*R w
    (∀ w,0≤T w) ∧ Integrable (fun w ↦ (T w)^v) P ∧
      P[fun w ↦ (T w)^v | run.filtration 0] ≤ᵐ[P] fun _ ↦ (15200*cutoffCost η v k n)^v := by
  intro R T
  let γ := ((k:ℝ)/n)^lookBeta
  let A := 2/(η*sqrt n)
  let U := scaledDiss o η W (n-k) k
  let C := cutoffCost η v k n
  let D : ℝ := 1+log k+v
  have hv' : 0<v := by linarith
  have hlog := log_nonneg (Nat.one_le_cast.mpr hk : 1 ≤ (k:ℝ))
  have hD : 0≤D := by dsimp [D];linarith only [hlog,hv'.le]
  have hγ : 0≤γ := rpow_nonneg (by positivity) _
  have hA : 0≤A := by dsimp [A];positivity
  have hC : 0≤C := add_nonneg hD (mul_nonneg (mul_nonneg (sqrt_nonneg _) hγ) hA)
  have ht := mul_pos (Nat.cast_pos.mpr hk : 0<(k:ℝ)) hη
  have htn := mul_pos (Nat.cast_pos.mpr (hk.trans_le hkn) : 0<(n:ℝ)) hη
  have hR₀ w : 0≤R w := by dsimp [R,scaledResidual];rw [o.proxDisplacement_eq ht];positivity
  have hRm : Measurable R := (((o.proxDisplacement_lipschitz ht).continuous.measurable.comp
    (measurable_subtype_coe.comp ((run.adapted (n-k) (Nat.sub_le ..)).mono (run.filtration.le _) le_rfl))).div_const _)
  obtain ⟨hU₀,hUm,hUc⟩ := run.scaled_diss_data p o hη hk (show n-k+k≤n by omega)
  have hdom w : R w≤U w := div_le_div_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) (by positivity)
  have hRc : ∀ᵐ w ∂P, R w≤6*n := hUc.mono (fun w hw ↦ (hdom w).trans hw)
  have hRinit w : scaledResidual o η n (W 0 w) ≤ A := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [o.proxDisplacement_eq htn]
    exact hdiam _ (W 0 w).2 _ (o.prox_spec htn _).1
  have hI := integrable_bounded_rpow hRm hR₀ hRc hv'.le
  have hI' := integrable_bounded_rpow hUm hU₀ hUc hv'.le
  have hmono := condExp_mono (m := run.filtration 0) hI hI' (Filter.Eventually.of_forall
    fun w ↦ rpow_le_rpow (hR₀ w) (hdom w) hv'.le)
  have hdd := run.diss_scaled_window p o hη hk hkn (s := 0) (by simp) hv
  simp only [Nat.zero_add] at hdd
  have hR : P[fun w ↦ (R w)^v | run.filtration 0] ≤ᵐ[P] fun _ ↦ (7600*(sqrt v+γ*A))^v := by
    filter_upwards [hmono,hdd] with w h₁ h₂
    refine (h₁.trans h₂).trans (rpow_le_rpow ?_ ?_ hv'.le)
    · have hpos : 0≤scaledResidual o η n (W 0 w) := by
        dsimp [scaledResidual];rw [o.proxDisplacement_eq htn];positivity
      positivity
    · gcongr
      exact hRinit w
  have hbase : 0≤7600*(sqrt v+γ*A) := by positivity
  obtain ⟨hI₂,hC₂⟩ := condExp_past_scaled_moment (R := fun _ : Ω ↦ sqrt v) (run.filtration.le 0)
    measurable_const hRm (fun _ ↦ sqrt_nonneg _) hR₀ (fun _ ↦ le_rfl) hRc hbase hv'.le hR
  have hQB : sqrt v*(7600*(sqrt v+γ*A)) ≤ 7600*C := by
    change _ ≤ 7600*(1+log k+v+sqrt v*γ*A)
    nlinarith only [sq_sqrt hv'.le,hlog]
  have hZ := hC₂.trans (Filter.Eventually.of_forall (fun _ ↦ rpow_le_rpow
    (mul_nonneg (sqrt_nonneg _) hbase) hQB hv'.le))
  have hDle : D≤7600*C := by
    have hh : D ≤ C := le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sqrt_nonneg _) hγ) hA)
    linarith
  have hY : P[(fun _ : Ω ↦ D^v) | run.filtration 0] ≤ᵐ[P] fun _ ↦ (7600*C)^v := by
    rw [condExp_const (run.filtration.le 0)]
    exact Filter.Eventually.of_forall fun _ ↦ rpow_le_rpow hD hDle hv'.le
  have hTm : Measurable T := measurable_const.add (measurable_const.mul hRm)
  have hT₀ w : 0≤T w := add_nonneg hD (mul_nonneg (sqrt_nonneg _) (hR₀ w))
  have hTcap : ∀ᵐ w ∂P, T w≤D+sqrt v*(6*n) := hRc.mono (fun w hw ↦
    add_le_add_right (mul_le_mul_of_nonneg_left hw (sqrt_nonneg _)) D)
  refine ⟨hT₀,integrable_bounded_rpow hTm hT₀ hTcap hv'.le,?_⟩
  have ht' := condExp_two_majorants (by linarith : 1≤v) (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1)
    (by norm_num) T (fun _ ↦ D) (fun w ↦ sqrt v*R w) (fun _ ↦ 7600*C) hTm hT₀ (fun _ ↦ hD)
    (fun w ↦ mul_nonneg (sqrt_nonneg _) (hR₀ w)) (fun _ ↦ mul_nonneg (by norm_num) hC)
    (fun w ↦ by simp [T,D]) (integrable_const _) hI₂ hY hZ
  convert ht' using 1
  ext w
  dsimp [C];ring_nf

end LastIterate
