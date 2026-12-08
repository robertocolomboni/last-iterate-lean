module

public import LastIterate.Forecast.MidpointMoments

/-! Conditional variation of the predicted risk, with either source
quantity, for a genuine stopping time and a measurable target lag. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.variation_slope_window
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {s j N : ℕ}
    (hj : 0<j) (hjN : j≤N) (hn : s+N=n) {v : ℝ} (hv : 2≤v) :
    P[fun w ↦ (forecastVariation o hη W n s (N-j) w)^v | run.filtration s] ≤ᵐ[P] fun w ↦
      (1000000000000*forecastCost N j v (midpointSlope o hη N (W s w)))^v := by
  let h := N/2
  let k := N-h
  let q := min j k
  let u := s+h
  let M := forecastVariation o hη W n s (N-j)
  let M₁ := forecastVariation o hη W n s h
  let M₂ := forecastVariation o hη W n u (k-q)
  let θ := fun w ↦ midpointSlope o hη N (W s w)
  let e := scaledTracking o hη W s N
  let A := fun w ↦ forecastCost N j v (θ w)
  let T := fun w ↦ A w+2*sqrt v*e w
  let c : ℝ := 5000000000
  have hv' : 0<v := by linarith
  have hN := hj.trans_le hjN
  have hh : h<N := by dsimp [h];omega
  have hk : 0<k := Nat.sub_pos_of_lt hh
  have huk : u+k=n := by dsimp [u,k];omega
  have hq : 0<q := lt_min hj hk
  have hqk : q≤k := min_le_right .. 
  obtain ⟨hA₀,hT₀,hTi,hT,hM₁⟩ := run.midpoint_moment_data p o hη hj hjN hn.le hv
  rw [hn] at hM₁
  have hlog : log ((k:ℝ)/q) ≤ log ((N:ℝ)/j) := by
    apply log_le_log (div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hq))
    by_cases h' : j≤k
    · rw [show q=j from min_eq_left h']
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg j)
    · rw [show q=k from min_eq_right (le_of_not_ge h'),div_self (Nat.cast_ne_zero.mpr hk.ne')]
      exact (one_le_div (Nat.cast_pos.mpr hj)).mpr (Nat.cast_le.mpr hjN)
  have hrest := run.variation_residual_window p o hη hq hqk huk.le hv
  rw [huk] at hrest
  have hcond : P[fun w ↦ (M₂ w)^v | run.filtration u] ≤ᵐ[P] fun w ↦ (c*T w)^v := by
    refine hrest.trans (Filter.Eventually.of_forall fun w ↦ ?_)
    have hr : 0≤scaledResidual o η k (W u w) := by
      dsimp [scaledResidual];rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hk) hη)];positivity
    have h₀ := (forecastCost_basic hq hqk hv'.le hr).1
    have hmid : scaledResidual o η k (W u w) ≤ θ w+2*e w := (forecast_midpoint_bounds o hη W s hN w).2
    apply rpow_le_rpow (mul_nonneg (by norm_num) h₀) _ hv'.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change 1+log ((k:ℝ)/q)+v+sqrt v*scaledResidual o η k (W u w) ≤
      (1+log ((N:ℝ)/j)+v+sqrt v*θ w)+2*sqrt v*e w
    linarith only [hlog,mul_le_mul_of_nonneg_left hmid (sqrt_nonneg v)]
  have heq : (fun w ↦ (c*T w)^v) = c^v • (fun w ↦ (T w)^v) := by
    funext w
    exact mul_rpow (by dsimp [c];norm_num) (hT₀ w)
  rw [heq] at hcond
  have hmono := condExp_mono (m := run.filtration s) integrable_condExp (hTi.smul (c^v)) hcond
  have htower := condExp_condExp_of_le (f := fun w ↦ (M₂ w)^v) (μ := P)
    (run.filtration.mono (Nat.le_add_right s h)) (run.filtration.le u)
  let B := fun w ↦ 500000000000*A w
  have hB₀ w : 0≤B w := mul_nonneg (by norm_num) (hA₀ w)
  have hM₂ : P[fun w ↦ (M₂ w)^v | run.filtration s] ≤ᵐ[P] fun w ↦ (B w)^v := by
    filter_upwards [hmono,htower,condExp_smul (μ := P) (c^v) (fun w ↦ (T w)^v) (run.filtration s),hT]
      with w h₁ h₂ h₃ h₄
    rw [h₂,h₃,Pi.smul_apply,smul_eq_mul] at h₁
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₄ (rpow_nonneg (by dsimp [c];norm_num) v)).trans ?_)
    rw [← mul_rpow (by dsimp [c];norm_num) (mul_nonneg (by norm_num) (hA₀ w))]
    apply rpow_le_rpow (mul_nonneg (by dsimp [c];norm_num) (mul_nonneg (by norm_num) (hA₀ w))) _ hv'.le
    change c*(96*A w) ≤ 500000000000*A w
    dsimp [c];linarith only [show 0≤A w from hA₀ w]
  have hM₁' : P[fun w ↦ (M₁ w)^v | run.filtration s] ≤ᵐ[P] fun w ↦ (B w)^v :=
    hM₁.trans (Filter.Eventually.of_forall fun w ↦ rpow_le_rpow (mul_nonneg (by norm_num) (hA₀ w))
      (mul_le_mul_of_nonneg_right (by norm_num : (18432:ℝ)≤500000000000) (hA₀ w)) hv'.le)
  have hI (a b : ℕ) (hab : a+b≤n) := integrable_bounded_rpow (run.forecastVariation_measurable p o hη n hab)
    (forecastVariation_nonneg o hη W n a b) ((run.forecastVariation_cap p o hη).mono fun _ hw ↦ hw a b hab) hv'.le
  have hsum w : M w ≤ 1*M₁ w+1*M₂ w := by
    have hh' : N-j ≤ h+(k-q) := by dsimp [k,q];omega
    simpa [M,M₁,M₂,u] using (forecastVariation_mono o hη W n s hh' w).trans
      (forecastVariation_splice o hη W n s h (k-q) w)
  have hp := condExp_two_majorants (by linarith : 1≤v) (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1)
    (by norm_num) M M₁ M₂ B (run.forecastVariation_measurable p o hη _ (by omega))
    (forecastVariation_nonneg o hη W n s (N-j)) (forecastVariation_nonneg o hη W n s h)
    (forecastVariation_nonneg o hη W n u (k-q)) hB₀ hsum (hI s h (by omega)) (hI u (k-q) (by omega)) hM₁' hM₂
  convert hp using 1
  ext w
  dsimp [B,A,θ];ring_nf

theorem FiniteSampleRun.variation_slope_stopped
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {v : ℝ} (hv : 2 ≤ v)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ w, 0<K w) (hn : ∀ w, σ w+K w≤n) :
    ∀ᵐ w ∂P, (P[fun a ↦ (forecastVariation o hη W n (σ a) (n-σ a-K a) a)^v |
      hσ.measurableSpace] w)^(v⁻¹) ≤
        1000000000000*forecastCost (n-σ w) (K w) v (midpointSlope o hη (n-σ w) (W (σ w) w)) := by
  apply run.forecast_stopped_bound p o hη (by linarith : 0<v) σ K hσ hK hk hn
    (fun s k w ↦ 1000000000000*forecastCost (n-s) k v (midpointSlope o hη (n-s) (W s w)))
  · intro s k h₁ h₂ w
    exact mul_nonneg (by norm_num) (forecastCost_basic h₁ (by omega) (by linarith : 0≤v)
      (mul_nonneg (sqrt_nonneg _) Metric.infDist_nonneg)).1
  · intro s k h₁ h₂
    exact run.variation_slope_window p o hη h₁ (by omega) (Nat.add_sub_of_le (by omega)) hv

/-- Both forms of Lemma orbit:variation from the normalized finite run,
using its constructed population objective and no bound on any forecast
process as an assumption. -/
theorem FiniteSampleRun.orbit_variation
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hconv : Convex ℝ H) (hclosed : IsClosed H) (hη : 0<η)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ w, 0<K w) (hn : ∀ w, σ w+K w≤n) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let M := fun w ↦ forecastVariation o hη W n (σ w) (n-σ w-K w) w
    ∀ v : ℝ, 2≤v → ∀ᵐ w ∂P, let Mnorm := (P[fun a ↦ (M a)^v | hσ.measurableSpace] w)^(v⁻¹)
      let N := n-σ w
      Mnorm≤5000000000*forecastCost N (K w) v (scaledResidual o η N (W (σ w) w)) ∧
        Mnorm≤1000000000000*forecastCost N (K w) v (midpointSlope o hη N (W (σ w) w)) := by
  intro o _ v hv
  filter_upwards [run.variation_residual_stopped p o hη hv σ K hσ hK hk hn,
    run.variation_slope_stopped p o hη hv σ K hσ hK hk hn] with w h₁ h₂
  exact ⟨h₁,h₂⟩

end LastIterate
