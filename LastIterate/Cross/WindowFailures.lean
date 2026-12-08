module

public import LastIterate.Cross.Dates
public import LastIterate.Forecast.Midcut
public import LastIterate.Panel.LocalMotion

/-! Masked conditional exceptions for an actual fixed starting cell.
The predictable slope test is retained; its bound is not asserted on
outcomes where the algorithm does not start. -/

public section
namespace LastIterate.Cross
open Set Filter Real MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem masked_moment_tail {X : Ω → ℝ} {I : Set Ω} (hm : m≤mΩ) (hI : MeasurableSet[m] I)
    (hX : Measurable X) (h₀ : ∀ w,0≤X w) {u b : ℝ} (hu : 0<u) (hb : 0<b)
    (hi : Integrable (fun w ↦ (X w)^u) P) (hc : ∀ᵐ w ∂P,w∈I → P[fun w ↦ (X w)^u | m] w≤b^u) :
    P[(I∩{w | exp 1*b≤X w}).indicator (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P] fun _ ↦ exp (-u) := by
  let Y := I.indicator X
  have hY : Measurable Y := hX.indicator (hm _ hI)
  have hn w : 0≤Y w := by by_cases hw : w∈I <;> simp [Y,hw,h₀]
  have he : (fun w ↦ (Y w)^u) = I.indicator (fun w ↦ (X w)^u) := by
    ext w
    by_cases hw : w∈I <;> simp [Y,hw,zero_rpow hu.ne']
  have htail := condExp_indicator hi hI
  rw [← he] at htail
  have hc' : P[fun w ↦ (Y w)^u | m] ≤ᵐ[P] fun _ ↦ b^u := by
    filter_upwards [htail,hc] with w h hbound
    rw [h]
    by_cases hw : w∈I
    · simpa [hw] using hbound hw
    · simp [hw,rpow_nonneg hb.le]
  have yi : Integrable (fun w ↦ (Y w)^u) P := he ▸ hi.indicator (hm _ hI)
  have H := Panel.condExp_moment_tail hY hn hb hu yi hc'
  have hs : {w | exp 1*b≤Y w}=I∩{w | exp 1*b≤X w} := by
    ext w
    by_cases hw : w∈I <;> simp [Y,hw,not_le.mpr (mul_pos (exp_pos 1) hb)]
  rwa [hs] at H

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem variation_failure (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s N t : ℕ} (ht : 0<t) (htN : t≤N) (hn : s+N=n) {u z : ℝ} (hu : 2≤u) (hz : 0≤z)
    {I : Set Ω} (hI : MeasurableSet[run.filtration s] I)
    (hstart : ∀ w∈I,midpointSlope o hη N (W s w)≤z) :
    let b := 1000000000000*forecastCost N t u z
    P[(I∩{w | exp 1*b≤forecastVariation o hη W n s (N-t) w}).indicator (fun _ ↦ (1:ℝ)) | run.filtration s]
      ≤ᵐ[P] fun _ ↦ exp (-u) := by
  intro b
  have hu' : 0<u := by linarith
  have hb' := (forecastCost_basic ht htN hu'.le hz).2.1
  have hb : 0<b := mul_pos (by norm_num) (hu'.trans_le hb')
  have hm := run.forecastVariation_measurable p o hη n (s := s) (h := N-t) (by omega)
  have h₀ := forecastVariation_nonneg o hη W n s (N-t)
  apply masked_moment_tail (run.filtration.le _) hI hm h₀ hu' hb
    (integrable_bounded_rpow hm h₀ ((run.forecastVariation_cap p o hη).mono fun _ h ↦ h s (N-t) (by omega)) hu'.le)
  filter_upwards [run.variation_slope_window p o hη ht htN hn hu] with w h
  intro hw
  refine h.trans (rpow_le_rpow (mul_nonneg (by norm_num) (forecastCost_basic ht htN hu'.le
    (mul_nonneg (sqrt_nonneg _) Metric.infDist_nonneg)).1) ?_ hu'.le)
  dsimp [b,forecastCost]
  gcongr
  exact hstart _ hw

theorem motion_failure (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s N j : ℕ} (hj : 0<j) (hjN : 2*j≤N) (hn : s+N=n) {u L : ℝ} (hu : 2≤u)
    (hL : 0≤L) (hjL : j≤largeLag N L) {I : Set Ω} (hI : MeasurableSet[run.filtration s] I)
    (hstart : ∀ w∈I,midpointSlope o hη N (W s w)≤L) :
    let b := 2190000*sqrt u
    P[(I∩{w | exp 1*b≤scaledDiss o η W (n-j) j w}).indicator (fun _ ↦ (1:ℝ)) | run.filtration s]
      ≤ᵐ[P] fun _ ↦ exp (-u) := by
  intro b
  have hu' : 0<u := by linarith
  have hb : 0<b := mul_pos (by norm_num) (sqrt_pos.mpr hu')
  obtain ⟨h₀,hm,hcap⟩ := run.scaled_diss_data p o hη hj (show n-j+j≤n by omega)
  apply masked_moment_tail (run.filtration.le _) hI hm h₀ hu' hb (integrable_bounded_rpow hm h₀ hcap hu'.le)
  filter_upwards [run.midcut_window p o hη hj (by omega : j≤N/2) hn hu] with w h
  intro hw
  have h₁ := damped_slope (by omega : 0<N) hjL hL (hstart _ hw)
  have h₂ : 1≤sqrt u := by simpa using sqrt_le_sqrt (show 1≤u by linarith)
  have hσ : 0≤midpointSlope o hη N (W s w) := mul_nonneg (sqrt_nonneg _) Metric.infDist_nonneg
  refine h.trans (rpow_le_rpow (by positivity) ?_ hu'.le)
  dsimp [b];linarith only [h₁,h₂]

end LastIterate.Cross
