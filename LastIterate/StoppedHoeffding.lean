module

public import LastIterate.ExcursionData
public import Mathlib.Probability.Moments.SubGaussian

/-! Conditional Hoeffding using the *length* of the sample loss interval.
Before stopping, centering translates an interval of length 2GR; using
only |X| ≤ 2GR here would lose a factor of four in the MGF exponent. -/

public section
namespace LastIterate
open MeasureTheory ProbabilityTheory Set Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η G : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [BorelSpace E] in
theorem PopulationLossOn.sample_noise_mgf (p : PopulationLossOn H μ loss G)
    (u w : H) (hmin : IsMinOn (populationRisk μ loss) H u) {b : ℝ} (hb : 0 ≤ b)
    (hd : G * ‖(w:E) - u‖ ≤ b) (t : ℝ) :
    (∫ s, exp (t * (excessRisk H μ loss w - (loss w s - loss u s))) ∂μ) ≤
      exp ((t*b)^2/2) := by
  let d := excessRisk H μ loss w
  let X := fun s ↦ d - (loss w s - loss u s)
  have hm (v : H) : Measurable (loss v) :=
    p.joint_measurable.comp ((measurable_const (a := v)).prodMk measurable_id)
  have hX : Measurable X := measurable_const.sub ((hm w).sub (hm u))
  have hbox : ∀ᵐ s ∂μ, X s ∈ Icc (d-b) (d+b) := by
    apply Filter.Eventually.of_forall
    intro s
    have h := abs_le.mp ((p.sample_lipschitz _ w.2 _ u.2 s).trans hd)
    exact ⟨sub_le_sub_left h.2 _, by dsimp [X]; linarith only [h.1]⟩
  have hc : ∫ s, X s ∂μ = 0 := by
    dsimp only [X]
    have hi : Integrable (fun s ↦ loss w s - loss u s) μ := (p.integrable w.2).sub (p.integrable u.2)
    rw [integral_sub (integrable_const d) hi,
      integral_const, integral_sub (p.integrable w.2) (p.integrable u.2)]
    simp [d, excessRisk, optimalRisk_eq_of_min u.2 hmin, populationRisk]
  have hh := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX.aemeasurable hbox hc).mgf_le t
  apply hh.trans_eq
  congr 1
  have h2b : 0 ≤ 2*b := by positivity
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
    show d+b-(d-b) = 2*b by ring, abs_of_nonneg h2b]
  ring

theorem FiniteSampleRun.stopped_noise_mgf (p : PopulationLossOn H μ loss G)
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) (hG : 0 ≤ G)
    (u : H) (hmin : IsMinOn (populationRisk μ loss) H u) (i : Fin n)
    {A : Set Ω} (hA : MeasurableSet[run.filtration i.val] A) {b : ℝ} (hb : 0 ≤ b)
    (hbound : ∀ ω ∈ A, G * ‖(W i.val ω : E) - u‖ ≤ b) (t : ℝ) :
    P[fun ω ↦ exp (t * A.indicator (lossNoise H μ loss W z u i.val) ω) | run.filtration i.val]
      ≤ᵐ[P] fun _ ↦ exp ((t*b)^2/2) := by
  classical
  let K : Ω × Z → ℝ := fun q ↦ exp (t * (if q.1 ∈ A then
      excessRisk H μ loss (W i.val q.1) - (loss (W i.val q.1) q.2 - loss u q.2) else 0))
  have hw := run.adapted i.val i.isLt.le
  have hR := (p.measurable_feasible_excess hG).comp hw
  have hm : Measurable[(run.filtration i.val).prod mZ] K := by
    have h1 : Measurable[(run.filtration i.val).prod mZ] (fun q : Ω × Z ↦ loss (W i.val q.1) q.2) :=
      p.joint_measurable.comp ((hw.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable[(run.filtration i.val).prod mZ] (fun q : Ω × Z ↦ loss u q.2) :=
      p.joint_measurable.comp ((measurable_const (a := u)).prodMk measurable_snd)
    exact (measurable_const.mul (Measurable.ite (measurable_fst hA)
      ((hR.comp measurable_fst).sub (h1.sub h2)) measurable_const)).exp
  have he : (fun ω ↦ K (ω, z i.val ω)) =
      fun ω ↦ exp (t * A.indicator (lossNoise H μ loss W z u i.val) ω) := by
    funext ω
    by_cases h : ω ∈ A <;> simp [K, h, lossNoise]
  have hmK : Measurable (fun ω ↦ K (ω, z i.val ω)) := (hm.mono (MeasurableSpace.prod_mono (run.filtration.le _) le_rfl) le_rfl).comp
    (measurable_id.prodMk (run.observed i))
  have hint : Integrable (fun ω ↦ K (ω, z i.val ω)) P := by
    apply (integrable_const (exp (|t| * (2*b)))).mono' hmK.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    simp only [K, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    by_cases ha : ω ∈ A
    · simp only [ha, ite_true]
      exact (p.abs_noise_le (W := W) (z := z) u hmin i.val ω).trans (by linarith only [hbound ω ha])
    · simp [ha, hb]
  have hh := condExp_fresh_sample (run.filtration.le _) (run.observed i) (run.fresh_indep i)
    (run.law i) hm hint
  rw [he] at hh
  filter_upwards [hh] with ω hω
  rw [hω]
  by_cases ha : ω ∈ A
  · simpa [K, ha] using p.sample_noise_mgf u (W i.val ω) hmin hb (hbound ω ha) t
  · simpa [K, ha]
      using Real.one_le_exp (show 0 ≤ (t*b)^2/2 by positivity)

end LastIterate
