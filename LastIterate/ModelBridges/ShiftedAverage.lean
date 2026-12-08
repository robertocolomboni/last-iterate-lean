module
public import LastIterate.AveragePAC
import all LastIterate.Averages

/-! Section 3.2 of the 66-page manuscript: the average of the POST-update
iterates differs from the PRE-update average only by the two endpoints.
The comparison holds on the simultaneous one-step event, not just in mean. -/
public section
namespace LastIterate
open Set MeasureTheory Real
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem shifted_average_sub (w : ℕ → E) (n : ℕ) :
    iterateAverage n (fun i ↦ w (i+1))-iterateAverage n w =
      (n:ℝ)⁻¹ • (w n-w 0) := by
  unfold iterateAverage
  rw [← smul_sub]
  congr 1
  have hs := Finset.sum_range_succ (f := w) n
  have ht := Finset.sum_range_succ' (f := w) n
  rw [hs] at ht
  apply (sub_eq_sub_iff_add_eq_add).mpr
  rw [add_comm (w n) _]
  exact ht.symm

omit [NormedSpace ℝ E] in
theorem endpoint_displacement_le_sum (w : ℕ → E) (n : ℕ) :
    ‖w n-w 0‖≤∑ i ∈ Finset.range n,‖w (i+1)-w i‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (norm_sub_le_norm_sub_add_norm_sub (w (k+1)) (w k) (w 0)).trans
      (by rw [add_comm]; exact add_le_add ih (le_refl _))

variable {H : Set E} {η G : ℝ} {n : ℕ}
    {w : ℕ → E} {L : ℕ → E → ℝ} {F : E → ℝ}

/-- The complete displayed chain at p.6, for every feasible path that
satisfies (5); both averages are feasible by convexity. -/
theorem HasSteps.shifted_average_chain (hs : HasSteps H w L η G n)
    (hη : 0≤η) (hG : 0≤G) (hn : 0<n) (hH : Convex ℝ H)
    (hw : ∀ i≤n,w i∈H)
    (hl : ∀ x∈H,∀ y∈H,|F x-F y|≤G*‖x-y‖) :
    let old := iterateAverage n w
    let new := iterateAverage n (fun i ↦ w (i+1))
    |F new-F old|≤(G/n)*‖w n-w 0‖ ∧
      (G/n)*‖w n-w 0‖≤(G/n)*∑ i ∈ Finset.range n,‖w (i+1)-w i‖ ∧
      (G/n)* (∑ i ∈ Finset.range n,‖w (i+1)-w i‖)≤η*G^2 := by
  intro old new
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ho : old∈H := iterateAverage_mem hH hn (fun i hi ↦ hw i hi.le)
  have hnew : new∈H := iterateAverage_mem hH hn (fun i hi ↦ hw (i+1) hi)
  have he : new-old=(n:ℝ)⁻¹ • (w n-w 0) := shifted_average_sub w n
  have hnorm : G*‖new-old‖=(G/n)*‖w n-w 0‖ := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn'.le),div_eq_mul_inv]
    ring
  have hsum : (∑ i ∈ Finset.range n,‖w (i+1)-w i‖)≤(n:ℝ)*(η*G) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range n,η*G :=
        Finset.sum_le_sum (fun i hi ↦ hs.motion hη hG (Finset.mem_range.mp hi) (hw i (Finset.mem_range.mp hi).le))
      _ = _ := by simp
  refine ⟨(hl new hnew old ho).trans_eq hnorm,
    mul_le_mul_of_nonneg_left (endpoint_displacement_le_sum w n) (div_nonneg hG hn'.le),?_⟩
  calc
    _ ≤ (G/n)*((n:ℝ)*(η*G)) := mul_le_mul_of_nonneg_left hsum (div_nonneg hG hn'.le)
    _ = _ := by field_simp

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : E → Z → ℝ} {D : ℝ} {x₀ : H} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z}

omit [BorelSpace E] [ProperSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem FiniteSampleRun.shifted_average_risk_ae
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hη : 0≤η) (hG : 0≤G)
    (hn : 0<n) (hH : Convex ℝ H) :
    ∀ᵐ ω ∂P, |populationRisk μ loss (iterateAverage n (fun i ↦ (W (i+1) ω:E))) -
      populationRisk μ loss (iterateAverage n (fun i ↦ (W i ω:E)))|≤η*G^2 := by
  filter_upwards [run.steps] with ω hs
  obtain ⟨h₁,h₂,h₃⟩ := hs.shifted_average_chain hη hG hn hH
    (fun i _ ↦ (W i ω).2) (fun _ hx _ hy ↦ p.abs_risk_sub_le hx hy)
  exact h₁.trans (h₂.trans h₃)

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
theorem PopulationLossOn.shifted_average_guarantees
    (p : PopulationLossOn H μ loss G) (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (hn : 0<n) (hη : 0<η) (hG : 0<G) (hc : IsClosed H) (hH : Convex ℝ H)
    (hatt : ∃ u∈H,IsMinOn (populationRisk μ loss) H u)
    (hD : Metric.infDist (x₀:E) (riskMinimizers H μ loss)≤D) :
    (∫ ω,excessRisk H μ loss (iterateAverage n (fun i ↦ (W (i+1) ω:E))) ∂P)≤
      D^2/(2*n*η)+3*η*G^2/2 ∧
    ∀ δ : ℝ,0<δ → δ<1 →
      1-δ≤P.real {ω | excessRisk H μ loss (iterateAverage n (fun i ↦ (W (i+1) ω:E)))≤
        19*(D^2/(n*η)+η*G^2*log (exp 1/δ))} := by
  let A ω := excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω:E)))
  let B ω := excessRisk H μ loss (iterateAverage n (fun i ↦ (W (i+1) ω:E)))
  have hm (i : ℕ) (hi : i≤n) : Measurable (W i) :=
    (run.adapted i hi).mono (run.filtration.le i) le_rfl
  have hrisk : Measurable (fun u : H ↦ excessRisk H μ loss u) :=
    ((continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith hG.le).continuousOn).measurable).sub_const _
  have hi (i : ℕ) (hi : i≤n) : Integrable (fun ω ↦ excessRisk H μ loss (W i ω)) P := by
    apply (integrable_const (D*G+i*η*G^2)).mono' (hrisk.comp (hm i hi)).aestronglyMeasurable
    filter_upwards [run.steps,run.initial] with ω hs h₀
    change ‖excessRisk H μ loss (W i ω)‖≤D*G+i*η*G^2
    rw [Real.norm_eq_abs,abs_of_nonneg (excessRisk_nonneg (W i ω).2 hatt)]
    exact hs.population_excess_cap p hη.le hG.le (fun j _ ↦ (W j ω).2) hc hatt
      (by simpa only [h₀] using hD) hi
  have hA : Integrable A P :=
    p.integrable_excessRisk_iterateAverage hG.le hH hn hatt W (fun i hi' ↦ hm i hi'.le) (fun i hi' ↦ hi i hi'.le)
  have hB : Integrable B P :=
    p.integrable_excessRisk_iterateAverage hG.le hH hn hatt (fun i ↦ W (i+1))
      (fun i hi' ↦ hm (i+1) hi') (fun i hi' ↦ hi (i+1) hi')
  have hab : ∀ᵐ ω ∂P,B ω≤A ω+η*G^2 := by
    filter_upwards [run.shifted_average_risk_ae p hη.le hG.le hn hH] with ω h
    dsimp [A,B,excessRisk]
    linarith only [(le_abs_self _).trans h]
  obtain ⟨he,hp⟩ := p.average_guarantees run hn hη hG hc hH hatt hD
  refine ⟨?_,?_⟩
  · have h := integral_mono_ae hB (hA.add (integrable_const _)) hab
    change (∫ ω,B ω ∂P)≤∫ ω,A ω+η*G^2 ∂P at h
    rw [integral_add hA (integrable_const _),integral_const,probReal_univ,one_smul] at h
    change (∫ ω,A ω ∂P)≤_ at he
    change (∫ ω,B ω ∂P)≤_
    linarith only [h,he]
  · intro δ hδ hδ'
    have hlog : 1≤log (exp 1/δ) := by
      rw [log_div (exp_pos _).ne' hδ.ne',log_exp]
      linarith only [log_nonpos hδ.le hδ'.le]
    have hr : η*G^2≤D^2/(n*η)+η*G^2*log (exp 1/δ) := by
      have h := mul_le_mul_of_nonneg_left hlog (mul_nonneg hη.le (sq_nonneg G))
      linarith only [h,show 0≤D^2/(n*η) by positivity]
    refine (hp δ hδ hδ').trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_))
    filter_upwards [hab] with ω hω
    intro hgood
    change A ω≤18*(D^2/(n*η)+η*G^2*log (exp 1/δ)) at hgood
    change B ω≤19*(D^2/(n*η)+η*G^2*log (exp 1/δ))
    linarith only [hω,hgood,hr]

end LastIterate
