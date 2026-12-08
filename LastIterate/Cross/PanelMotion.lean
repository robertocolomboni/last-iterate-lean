module

public import LastIterate.Cross.WindowFailures
public import LastIterate.Panel.LocalWindows

/-! Instantiate the masked motion hypothesis required for panel:local
at every real comparison window, without conditioning on acceptance. -/

public section
namespace LastIterate.Cross
open Set Filter Real MeasureTheory ProbabilityTheory Panel

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem panel_motion_failure (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s N J : ℕ} (hJN : 2*J≤N) (hn : s+N=n) {u L : ℝ} (hu : 2≤u)
    (hL : 0≤L) (hJL : J≤largeLag N L) {I : Set Ω} (hI : MeasurableSet[run.filtration s] I)
    (hstart : ∀ w∈I,midpointSlope o hη N (W s w)≤L) {j : ℕ} (hj : 0<j) (hjJ : j≤J) :
    CondSmall P (run.filtration s) (I∩{w | exp 1*4380000*η*sqrt (j*u)≤panelMotion o η W (n-j) j w})
      (exp (-u)) := by
  let D := dissSize o η W (n-j) j
  let A := {w | exp 1*4380000*η*sqrt (j*u)≤panelMotion o η W (n-j) j w}
  let B := {w | exp 1*(2190000*sqrt u)≤scaledDiss o η W (n-j) j w}
  have hI' := run.filtration.le s _ hI
  have hm := (panelMotion_measurable run o hη hj (show n-j+j≤n by omega)).mono (run.filtration.le _) le_rfl
  have hB := (run.scaled_diss_data p o hη hj (show n-j+j≤n by omega)).2.1
  apply CondSmall.of_subset (hI'.inter (measurableSet_le measurable_const hm)) (hI'.inter (measurableSet_le measurable_const hB))
    (inter_subset_inter_right I (show A⊆B from ?_)) (motion_failure run p o hη hj (by omega) hn hu hL (hjJ.trans hJL) hI hstart)
  intro w hw
  have h₁ : windowMotion W (n-j) j w ≤ D w := le_max_right ..
  have h₂ : o.proxDisplacement (j*η) (W (n-j) w) ≤ D w := (le_max_left ..).trans (le_max_left ..)
  have hh : exp 1*4380000*η*sqrt (j*u) ≤ windowMotion W (n-j) j w + o.proxDisplacement (j*η) (W (n-j) w) := hw
  change exp 1*(2190000*sqrt u)≤D w/(η*sqrt j)
  apply (le_div_iff₀ (mul_pos hη (sqrt_pos.mpr (Nat.cast_pos.mpr hj)))).mpr
  rw [sqrt_mul (Nat.cast_nonneg j)] at hh
  linarith only [hh,h₁,h₂]

end LastIterate.Cross
