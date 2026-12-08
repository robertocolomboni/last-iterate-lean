module
public import LastIterate.Panel.VectorMGF
public import Mathlib.Probability.Moments.Variance

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Panel.Exposure
open Set MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Z) [IsProbabilityMeasure μ] {H : Z → E}

theorem centered_second (h : Measurable H) (hb : ∀ z, ‖H z‖≤2) (hz : ∫ z,H z ∂μ = 0)
    (j : ℕ) (v : E) :
    (∫ z, ‖endpoint H v z‖^2 ∂law μ j) = ‖v‖^2 + j*(∫ z, ‖H z‖^2 ∂μ) := by
  have hI : Integrable H μ := (integrable_const (2:ℝ)).mono' h.aestronglyMeasurable (.of_forall hb)
  have hI₂ : Integrable (fun z ↦ ‖H z‖^2) μ := test_int h hb (continuous_id.pow 2)
  induction j generalizing v with
  | zero => simp [endpoint]
  | succ j ih =>
    rw [split_test μ h hb v j (g:=fun s ↦ s^2) (continuous_id.pow 2)]
    simp_rw [ih]
    have hs : Integrable (fun t ↦ ‖v+H t‖^2) μ := test_int (measurable_const.add h)
      (fun t ↦ (norm_add_le v (H t)).trans (add_le_add le_rfl (hb t))) (continuous_id.pow 2)
    have hi : Integrable (fun t ↦ 2*⟪v,H t⟫) μ := (hI.const_inner v).const_mul _
    rw [integral_add hs (integrable_const _),integral_const,probReal_univ,one_smul]
    simp_rw [norm_add_sq_real]
    have hsum : Integrable (fun t ↦ ‖v‖^2+2*⟪v,H t⟫) μ := (integrable_const _).add hi
    rw [integral_add hsum hI₂,integral_add (integrable_const (‖v‖^2)) hi,
      integral_const_mul,integral_inner hI v,hz,integral_const,probReal_univ,one_smul,inner_zero_right]
    push_cast; ring

theorem expected_norm (h : Measurable H) (hb : ∀ z, ‖H z‖≤2) (hz : ∫ z,H z ∂μ = 0) (j : ℕ) :
    meanNorm μ H j 0 ≤ 2*sqrt j := by
  let Y (z : Fin j → Z) := ‖endpoint H 0 z‖
  have hY : MemLp Y 2 (law μ j) := MemLp.of_bound (endpoint_meas h 0 j).norm.aestronglyMeasurable
    (‖(0:E)‖+2*j) (.of_forall fun z ↦ by simpa [Y] using endpoint_bound hb (0:E) z)
  have hv := variance_nonneg Y (law μ j)
  rw [variance_eq_sub hY] at hv
  have h₄ : (∫ z, ‖H z‖^2 ∂μ) ≤ 4 := by
    have hI : Integrable (fun z ↦ ‖H z‖^2) μ := test_int h hb (continuous_id.pow 2)
    calc _ ≤ ∫ _ : Z, (4:ℝ) ∂μ := integral_mono hI
           (integrable_const _) (fun z ↦ by nlinarith [hb z,norm_nonneg (H z)])
         _ = _ := by simp
  have h₂ := centered_second μ h hb hz j 0
  change 0 ≤ (∫ z,Y z^2 ∂law μ j) - (meanNorm μ H j 0)^2 at hv
  change (∫ z,Y z^2 ∂law μ j) = _ at h₂
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at h₂
  nlinarith only [hv,h₂,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg j : 0≤(j:ℝ)),sq_sqrt (Nat.cast_nonneg j),sqrt_nonneg j]

/-- With j independent, centered vectors of norm at most 2, the norm of
their common-sample sum is at most 16 sqrt(ju) except with probability
exp(-u). No estimate on raw sample-loss values is used. -/
theorem vector_sum_tail (h : Measurable H) (hb : ∀ z, ‖H z‖≤2) (hz : ∫ z,H z ∂μ = 0)
    (j : ℕ) (hj : 0<j) {u : ℝ} (hu : 2≤u) :
    (law μ j).real {z | 16*sqrt ((j:ℝ)*u) ≤ ‖∑ i,H (z i)‖} ≤ exp (-u) := by
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hu' : 0<u := by linarith
  have hs : sqrt (j:ℝ) ≤ sqrt ((j:ℝ)*u) := sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left (by linarith : (1:ℝ)≤u) hj'.le])
  have hm := expected_norm μ h hb hz j
  let a := 8*sqrt ((j:ℝ)*u)
  have htail := (norm_subgaussian μ h hb j 0).measure_ge_le (ε:=a) (by dsimp [a]; positivity)
  apply (measureReal_mono (μ:=law μ j) ?_).trans (htail.trans ?_)
  · intro z hbad
    change a ≤ ‖endpoint H 0 z‖-meanNorm μ H j 0
    change 16*sqrt ((j:ℝ)*u) ≤ ‖∑ i,H (z i)‖ at hbad
    simp only [endpoint,zero_add,a]
    linarith only [hm,hs,hbad,sqrt_nonneg ((j:ℝ)*u)]
  · apply exp_le_exp.mpr
    push_cast; dsimp [a]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [sq_sqrt (mul_nonneg hj'.le hu'.le),mul_nonneg hj'.le hu'.le]

end LastIterate.Panel.Exposure
