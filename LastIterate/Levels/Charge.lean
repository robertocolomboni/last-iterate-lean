module

public import LastIterate.Levels.ClosedCharge

/-! Conditional charging at the start of the required tracking deviation. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- The prior event is not discarded: its probability remains as a factor
when charging the tracking deviation. -/
theorem probReal_inter_le_of_condExp (hm : m≤mΩ) {I A : Set Ω} (hI : MeasurableSet[m] I)
    (hA : MeasurableSet A) {c : ℝ}
    (ht : P[A.indicator (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P] fun _ ↦ c) :
    P.real (I ∩ A) ≤ c*P.real I := by
  have h := setIntegral_mono_ae (s := I) integrable_condExp.integrableOn
    ((integrable_const c (μ := P)).integrableOn) ht
  rw [setIntegral_condExp hm ((integrable_const _).indicator hA) hI,integral_indicator hA] at h
  simpa [Measure.restrict_restrict hA,mul_comm,inter_comm] using h

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.rescaled_tracking_charge
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s h k : ℕ}
    (hh : 0<h) (hk : 0<k) (hsize : h≤256*k) (hn : s+h≤n) {t : ℝ} (ht : 64≤t)
    {I : Set Ω} (hI : MeasurableSet[run.filtration s] I) :
    P.real (I ∩ {w | t ≤ intervalError o hη W s h k w}) ≤
      exp (-(9/131072)*t^2)*P.real I := by
  let A := trackingEvent o hη W s h (t/16)
  have ht' : 4≤t/16 := by linarith
  have hbound := run.tracking_fixed_window p o hη ht' hh hn
  have hreal := probReal_inter_le_of_condExp (run.filtration.le s) hI
    (run.trackingEvent_measurable o hη (t/16) hn) hbound
  have hroot : sqrt h ≤ 16*sqrt k := by
    have hh := sqrt_le_sqrt (show (h:ℝ)≤256*(k:ℝ) by exact_mod_cast hsize)
    rwa [sqrt_mul (by norm_num),show (256:ℝ)=16^2 by norm_num,sqrt_sq (by norm_num)] at hh
  have hsub : {w | t ≤ intervalError o hη W s h k w} ⊆ A := by
    intro w hw
    apply (trackingError_ge_iff o hη W s h w _).mp
    refine le_trans ?_ ((le_div_iff₀ (mul_pos hη (sqrt_pos.mpr (Nat.cast_pos.mpr hk)))).mp hw)
    nlinarith only [mul_le_mul_of_nonneg_left hroot (show 0≤t*η by positivity [show 0≤t by linarith])]
  refine (measureReal_mono (μ := P) (inter_subset_inter_right I hsub)).trans ?_
  convert hreal using 2
  ring_nf

@[expose] noncomputable def steepChargeSet (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n j a : ℕ) (level z u : ℝ) : Set Ω :=
  scaleForecast o hη W n j a ⁻¹' witnessPossibility H (populationRisk μ loss)
    (optimalRisk H μ loss) η level z u j a

theorem FiniteSampleRun.steep_charge
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    {j a : ℕ} (hj : 16≤j) (hn : steepLag j a≤n) (level z u : ℝ) (hu : 64≤u) :
    let I := steepChargeSet o hη W n j a level z u
    P.real (I ∩ {w | u≤scaleRandomEntry o hη W n j a w}) ≤
      exp (-(9/131072)*(u*2^(a-1))^2)*P.real I := by
  intro I
  have hi : MeasurableSet[run.filtration (n-steepLag j a)] I :=
    run.witness_event_adapted o hη hdiam j a level z u
  have he : {w | u≤scaleRandomEntry o hη W n j a w} =
      {w | u*2^(a-1)≤scaleError o hη W n j a w} := by
    ext w
    exact le_div_iff₀ (by positivity : (0:ℝ)<2^(a-1))
  rw [he]
  have ht : 64≤u*2^(a-1) := hu.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
  cases a with
  | zero =>
    simp only [steepLag,pow_zero,one_mul] at hn
    have hi₀ : MeasurableSet[run.filtration (n-j)] I := by
      have e : run.filtration (n-j)=run.filtration (n-steepLag j 0) := by simp [steepLag]
      rw [e];exact hi
    exact run.rescaled_tracking_charge p o hη (s := n-j) (k := j) (show 0<j/2 by omega)
      (by omega) (by omega) (by omega) ht hi₀
  | succ t =>
    let k := steepLag j t
    let K := steepLag j (t+1)
    have hk : 0<k := Nat.mul_pos (by positivity) (by omega)
    have hK : K=256*k := steepLag_succ j t
    change K≤n at hn
    exact run.rescaled_tracking_charge p o hη (show 0<K-k by omega) hk (by omega) (by omega) ht hi

end LastIterate
