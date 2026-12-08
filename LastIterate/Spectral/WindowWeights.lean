module
public import LastIterate.Spectral.Shrink
public import LastIterate.Forecast.ScaledDiss
public import LastIterate.Refined.EnvelopeUnits
public import Mathlib.MeasureTheory.Function.Floor
/-! Measurability at the entry history, severity in the dissipation units,
and the exceptional one-lag moment when the shrinkage floor vanishes. -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement Refined Panel
open scoped BigOperators Classical
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit mΩ [IsProbabilityMeasure μ] in
theorem severity_sq (o : ProxObjective H (populationRisk μ loss)) (η : ℝ) (W : ℕ → Ω → H) (s k : ℕ) (w : Ω) :
    severity o η W s k w=(scaledResidual o η k (W s w))^2 := by
  rw [severity,scaledResidual,mul_comm η (k:ℝ),div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
omit mΩ [IsProbabilityMeasure μ] in
theorem entry_damping (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {h k : ℕ}
    (hh : 0<h) (hhk : h≤k) (hkh : k≤2*h) (W : ℕ → Ω → H) (s : ℕ) (w : Ω) :
    scaledResidual o η h (W s w)≤sqrt 2*sqrt (severity o η W s k w) := by
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr (hh.trans_le hhk)
  have hh' : 0<(h:ℝ) := Nat.cast_pos.mpr hh
  have hr x (hx : 0<x) : 0≤o.proxDisplacement (x*η) (W s w) := by rw [o.proxDisplacement_eq (mul_pos hx hη)]; positivity
  have hmon := o.proxDisplacement_mono (mul_pos hh' hη) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhk) hη.le) (W s w)
  have hpos : 0≤scaledResidual o η k (W s w) := div_nonneg (hr _ hk') (by positivity)
  rw [severity_sq,sqrt_sq hpos,scaledResidual,scaledResidual,mul_div_assoc']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hroot : sqrt (k:ℝ)≤sqrt 2*sqrt h := by
    rw [←sqrt_mul (by norm_num : (0:ℝ)≤2)]; exact sqrt_le_sqrt (by exact_mod_cast hkh)
  exact (mul_le_mul hmon (mul_le_mul_of_nonneg_left hroot hη.le) (by positivity) (hr _ hk')).trans_eq (by ring)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem shrink_measurable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s k : ℕ} (hs : s≤n) (hk : 0<k) (h : ℕ) :
    Measurable[run.filtration s] (fun w ↦ shrink h (severity o η W s k w)) := by
  have ha := mul_pos hη (Nat.cast_pos.mpr hk : 0<(k:ℝ))
  have hm : Measurable[run.filtration s] (W s) := run.adapted s hs
  have hA : Measurable[run.filtration s] (severity o η W s k) :=
    (((o.proxDisplacement_lipschitz ha).continuous.measurable.comp (measurable_subtype_coe.comp hm)).pow_const (2:ℕ)).div_const _
  let := run.filtration s
  apply Measurable.max measurable_const
  exact (measurable_const.div ((measurable_const.add hA).pow_const (1/(2*lookBeta)))).nat_floor

omit [IsProbabilityMeasure P] in
theorem one_radius (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {u : ℕ} (hu : u+1≤n) :
    ∀ᵐ w ∂P,rowRadius (scaleObjective o hη) (scaledPath η W) (u+1) 1 w≤2 := by
  have hLip x (hx : x∈H) y (hy : y∈H) : |populationRisk μ loss x-populationRisk μ loss y|≤‖x-y‖ := by simpa using p.abs_risk_sub_le hx hy
  filter_upwards [run.steps] with w he
  have h1 := he.motion hη.le (by norm_num) (by omega : u<n) (W u w).2
  have hD : windowMotion W u 1 w≤η := by
    apply Finset.sup'_le; intro i hi
    have hit : i<2 := mem_range.mp hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simpa using hη.le
    · simpa using h1
  have h₂ := prox_cap o hLip hη (W u w).2
  rw [rescale_rowRadius o hη W _ (by decide : 0<1),Nat.add_sub_cancel]
  change η⁻¹*(windowMotion W u 1 w+o.proxDisplacement ((1:ℕ)*η) (W u w))≤2
  push_cast; rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add hD h₂) (inv_nonneg.mpr hη.le)).trans_eq (by field_simp;ring)
end LastIterate.Spectral
