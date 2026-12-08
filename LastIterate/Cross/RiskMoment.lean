module

public import LastIterate.Cross.ConfiguredTail
public import LastIterate.Cross.TailMean

/-! The actual terminal excess is integrable without any bounded
individual loss assumption. Integrate the all-confidence inequality on
the same experiment and keep a common constant for both clauses. -/

public section
namespace LastIterate.Cross
open Set Real MeasureTheory Signs
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem terminal_excess_integrable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) :
    Integrable (fun w ↦ excessRisk H μ loss (W n w)/η) P := by
  have hF : Measurable (fun x : H ↦ populationRisk μ loss x) :=
    p.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hw := (run.adapted n le_rfl).mono (run.filtration.le n) le_rfl
  have hi : Integrable (fun w ↦ populationRisk μ loss (W n w)-populationRisk μ loss x₀) P := by
    refine Integrable.of_bound ((hF.comp hw).sub_const _).aestronglyMeasurable 2 (.of_forall (fun w ↦ ?_))
    simpa only [Real.norm_eq_abs,one_mul] using (p.abs_risk_sub_le (W n w).2 x₀.2).trans
      (mul_le_mul_of_nonneg_left (hdiam _ (W n w).2 _ x₀.2) (by norm_num))
  have hh := (hi.add (integrable_const (excessRisk H μ loss x₀) (μ := P))).div_const η
  exact hh.congr (.of_forall fun w ↦ by dsimp [excessRisk];ring)

theorem terminal_joint (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (hd : 0<d) {C A : ℝ} (hC : 0<C)
    (hprob : ∀ δ : ℝ,0<δ → δ<1 → P.real {w | C*(A^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ))<
      excessRisk H μ loss (W n w)/η}≤δ) :
    (∀ δ : ℝ,0<δ → δ<1 → P.real {w | (5*C)*(A^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ))<
      excessRisk H μ loss (W n w)/η}≤δ) ∧
    ∫ w,excessRisk H μ loss (W n w)/η ∂P≤(5*C)*(A^2+(d:ℝ)^2) := by
  refine ⟨?_,mean_of_cross_confidence (terminal_excess_integrable run p hdiam) hC hd hprob⟩
  intro δ hδ hδ'
  have hh : 1≤exp 1*(d:ℝ)/δ := by
    apply (le_div_iff₀ hδ).mpr
    have he : 1≤exp 1 := by simpa only [exp_zero] using (exp_le_exp.mpr (by norm_num : (0:ℝ)≤1))
    have hd' : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
    linarith only [one_le_mul_of_one_le_of_one_le he hd',hδ']
  have hbase : 0≤A^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (log_nonneg hh))
  refine (measureReal_mono ?_).trans (hprob δ hδ hδ')
  intro w hw
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hC] : C≤5*C) hbase) hw

end LastIterate.Cross

