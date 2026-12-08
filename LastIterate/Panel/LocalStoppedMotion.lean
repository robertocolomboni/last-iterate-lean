module

public import LastIterate.Panel.LocalSlices

/-! # Reading the displayed motion moment on the actual stopped history -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem stopped_motion_on_cell (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {σ J : Ω → ℕ} (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω:WithTop ℕ)))
    {s L : ℕ} (hL : L≤n) (D : Set Ω) (hD : MeasurableSet[run.filtration s] D)
    (hcell : ∀ ω∈D,σ ω=s ∧ J ω=L) {C₀ u:ℝ} (hC : 0<C₀) (hu : 2≤u)
    (hmom : ∀ j,0<j → ∀ᵐ ω ∂P,j≤J ω →
      P[fun w ↦ (panelMotion o η W (n-j) j w)^u | hσ.measurableSpace] ω ≤ (C₀*η*sqrt (j*u))^u) :
    MotionOn P (run.filtration s) D o W n L η (exp 1*C₀) u := by
  intro j hj hjL
  let X := panelMotion o η W (n-j) j
  have hjn : n-j+j≤n := by omega
  have hXm := (panelMotion_measurable run o hη hj hjn).mono (run.filtration.le _) le_rfl
  have h₀ := panelMotion_nonneg o hη W (n-j) hj
  have hpos : 0<u := by linarith
  have hIn := integrable_bounded_rpow hXm h₀ (panelMotion_aecap run p o hη hj hjn) hpos.le
  have hEq : ∀ᵐ ω ∂P,σ ω=s → P[fun w ↦ (X w)^u | hσ.measurableSpace] ω =
      P[fun w ↦ (X w)^u | run.filtration s] ω := by
    apply (ae_restrict_iff' (run.filtration.le s _ (show MeasurableSet[run.filtration s] {ω | σ ω=s} by
      simpa using hσ.measurableSet_eq_of_countable s))).mp
    simpa [Filter.EventuallyEq] using condExp_stopping_time_ae_eq_restrict_eq_of_countable
      (μ:=P) (f:=fun w ↦ (X w)^u) hσ s
  have hm : ∀ᵐ ω ∂P, ω∈D → P[fun w ↦ (X w)^u | run.filtration s] ω ≤ (C₀*η*sqrt (j*u))^u := by
    filter_upwards [hEq,hmom j hj] with ω he hm
    intro hh; rw [← he (hcell ω hh).1]; exact hm ((hcell ω hh).2 ▸ hjL)
  simpa only [mul_assoc] using masked_moment_tail (run.filtration.le s) hD hXm h₀
    (by positivity : 0<C₀*η*sqrt (j*u)) hpos hIn hm

end LastIterate.Panel
