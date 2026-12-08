module

public import LastIterate.MartingaleTail
public import LastIterate.ExcursionData
import Mathlib.Tactic.Linarith

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/

public section
namespace LastIterate
open Set MeasureTheory ProbabilityTheory

theorem probReal_le_of_condExp_indicator_le {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet s) {C : ℝ}
    (h : P[s.indicator (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P] fun _ ↦ C) : P.real s ≤ C := by
  have hi := integral_mono_ae integrable_condExp (integrable_const C) h
  simpa [integral_condExp hm, integral_indicator hs] using hi

/-- Unconditional Chernoff estimate with a variance proxy b independent of
the crude integrability bound B (useful for a centered loss difference). -/
theorem azuma_terminal_of_mgf {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    {n : ℕ} (hn : 0 < n) {b B : ℝ} (hb : 0 < b)
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i))
    (hB : ∀ i < n, ∀ᵐ ω ∂P, |X i ω| ≤ B)
    (hmgf : ∀ i < n, ∀ t : ℝ, P[fun ω ↦ Real.exp (t * X i ω) | ℱ i] ≤ᵐ[P]
      fun _ ↦ Real.exp ((t*b)^2/2)) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ incrementSum X n ω} ≤ Real.exp (-(r^2)/(2*n*b^2)) := by
  apply probReal_le_of_condExp_indicator_le (ℱ.le 0) _
    (condExp_azuma_terminal_of_mgf ℱ (m := ℱ 0) le_rfl X hn hb hX hB hmgf hr)
  exact measurableSet_le measurable_const (Finset.measurable_sum _ fun i hi ↦
    (hX i (Finset.mem_range.mp hi)).mono (ℱ.le _) le_rfl)

/-- Unconditional real-probability version of the predictably masked bound. -/
theorem azuma_stopped {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (active : ℕ → Set Ω)
    {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    (hact : ∀ i < n, MeasurableSet[ℱ i] (active i))
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i)) (hint : ∀ i < n, Integrable (X i) P)
    (hcenter : ∀ i < n, P[X i | ℱ i] =ᵐ[P] 0)
    (hB : ∀ i < n, ∀ᵐ ω ∂P, ω ∈ active i → |X i ω| ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ incrementSum (fun i ↦ (active i).indicator (X i)) n ω} ≤
      Real.exp (-(r^2)/(2*n*b^2)) := by
  apply probReal_le_of_condExp_indicator_le (ℱ.le 0) _
    (condExp_azuma_stopped ℱ (m := ℱ 0) le_rfl X active hn hb hact hX hint hcenter hB hr)
  apply measurableSet_le measurable_const
  exact Finset.measurable_sum _ fun i hi ↦
    ((hX i (Finset.mem_range.mp hi)).mono (ℱ.le _) le_rfl).indicator
      (ℱ.le i _ (hact i (Finset.mem_range.mp hi)))

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η G D a : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- The manuscript's `eq:trajectory-excursion`, with non-strict crossing and
explicit constants C=1 and c=9/512. The conditional mean, increment bound,
and squared-distance recursion are all derived from the finite-sample run. -/
theorem FiniteSampleRun.trajectory_excursion
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) (p : PopulationLossOn H μ loss G)
    (hn : 0 < n) (hη : 0 < η) (hG : 0 < G) (ha : 2 ≤ a) (u : H)
    (hmin : IsMinOn (populationRisk μ loss) H u) (hD : ‖(x₀:E) - u‖ ≤ D) :
    P.real {ω | ∃ j ≤ n, D+a*(η*G)*Real.sqrt n ≤ ‖(W j ω:E)-u‖} ≤ Real.exp (-(9/512)*a^2) := by
  let R (i : ℕ) (ω : Ω) := ‖(W i ω:E) - u‖
  let ξ := lossNoise H μ loss W z u
  let X (i : ℕ) := (2*η) • ξ i
  have hR (i) (hi : i ≤ n) : Measurable[run.filtration i] (R i) :=
    ((continuous_subtype_val.sub continuous_const).norm.measurable).comp (run.adapted i hi)
  have hinit : ∀ᵐ ω ∂P, R 0 ω ≤ D := by
    filter_upwards [run.initial] with ω hh
    simpa [R, hh] using hD
  have hcent (i) (hi : i < n) := run.noise_centered p hG.le u hη.le hmin hD ⟨i,hi⟩
  have hX (i) (hi : i < n) : Measurable[run.filtration (i+1)] (X i) :=
    measurable_const.mul (run.noise_measurable p hG.le u ⟨i,hi⟩)
  have hXi (i) (hi : i < n) : Integrable (X i) P := (hcent i hi).1.smul _
  have hXc (i) (hi : i < n) : P[X i | run.filtration i] =ᵐ[P] 0 := by
    apply (condExp_smul (μ := P) (2*η) (ξ i) _).trans
    filter_upwards [(hcent i hi).2] with ω he
    change P[ξ i | run.filtration i] ω = 0 at he
    simp only [Pi.smul_apply, he, Pi.zero_apply, smul_zero]
  have hB (i) (_ : i < n) : ∀ᵐ ω ∂P, |X i ω| ≤ 4*(η*G)*R i ω := by
    apply Filter.Eventually.of_forall
    intro ω
    change |(2*η) * ξ i ω| ≤ _
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hη)]
    exact (mul_le_mul_of_nonneg_left (p.abs_noise_le (W := W) (z := z) u hmin i ω)
      (by positivity : 0 ≤ 2*η)).trans_eq (by dsimp [R]; ring)
  have hs (i) (hi : i < n) : ∀ᵐ ω ∂P, (R (i+1) ω)^2 ≤ (R i ω)^2 + (η*G)^2 + X i ω := by
    filter_upwards [run.sq_dist_step hη.le u hmin] with ω hh
    simpa only [R, X, ξ, mul_pow, Pi.smul_apply, smul_eq_mul] using hh i hi
  have he := condExp_trajectory_excursion run.filtration (m := run.filtration 0) le_rfl R X hn
    (mul_pos hη hG) ((norm_nonneg _).trans hD) ha hR (fun _ _ _ ↦ norm_nonneg _) hinit hX hXi hXc hB hs
  apply probReal_le_of_condExp_indicator_le (run.filtration.le 0) _ he
  change MeasurableSet {ω | ∃ j ≤ n, D+a*(η*G)*Real.sqrt n ≤ R j ω}
  have hset : {ω | ∃ j ≤ n, D+a*(η*G)*Real.sqrt n ≤ R j ω} =
      ⋃ j ∈ Finset.range (n+1), {ω | D+a*(η*G)*Real.sqrt n ≤ R j ω} := by ext ω; simp
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun j hj ↦
    measurableSet_le measurable_const ((hR j (by simpa using hj)).mono (run.filtration.le j) le_rfl)

/-- The corollary used in localization: maximal distance from the deterministic
initial point is controlled by radius 2D+aηG√n. -/
theorem FiniteSampleRun.trajectory_excursion_from_start
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) (p : PopulationLossOn H μ loss G)
    (hn : 0 < n) (hη : 0 < η) (hG : 0 < G) (ha : 2 ≤ a) (u : H)
    (hmin : IsMinOn (populationRisk μ loss) H u) (hD : ‖(x₀:E) - u‖ ≤ D) :
    P.real {ω | ∃ j ≤ n, 2*D+a*(η*G)*Real.sqrt n ≤ ‖(W j ω:E)-x₀‖} ≤
      Real.exp (-(9/512)*a^2) := by
  refine (measureReal_mono ?_).trans (run.trajectory_excursion p hn hη hG ha u hmin hD)
  rintro ω ⟨j, hj, hh⟩
  have ht := dist_triangle (W j ω:E) (u:E) (x₀:E)
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev (u:E) (x₀:E)] at ht
  exact ⟨j, hj, by linarith⟩

end LastIterate
