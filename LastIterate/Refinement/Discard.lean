module
public import LastIterate.Refinement.ExpectedPairs

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

@[expose] def badPair (R : ℝ) (x y : Ω → Euc d) : Set Ω := {w | R < ‖x w‖ ∨ R < ‖y w‖}
theorem badPair_measurable {x y : Ω → Euc d} (hx : Measurable x) (hy : Measurable y) (R : ℝ) :
    MeasurableSet (badPair R x y) :=
  (measurableSet_lt measurable_const hx.norm).union (measurableSet_lt measurable_const hy.norm)

theorem badPair_markov {R V : ℝ} (hR : 0<R) {x y : Ω → Euc d} (hx : Measurable x) (hy : Measurable y)
    (hi : Integrable (fun w ↦ ‖x w‖^4 + ‖y w‖^4) P)
    (hv : (∫ w,‖x w‖^4 + ‖y w‖^4 ∂P)≤V) : P.real (badPair R x y) ≤ V/R^4 := by
  have hs := badPair_measurable hx hy R
  let B := (badPair R x y).indicator (fun _ ↦ (1:ℝ))
  have hbi : Integrable B P := (integrable_const _).indicator hs
  have hdom (w) : R^4 * B w ≤ ‖x w‖^4 + ‖y w‖^4 := by
    by_cases hw : w∈badPair R x y
    · rw [show B w=1 from indicator_of_mem hw _,mul_one]
      rcases hw with h|h
      · exact (pow_le_pow_left₀ hR.le h.le 4).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_left₀ hR.le h.le 4).trans (le_add_of_nonneg_left (by positivity))
    · simp only [B,indicator_of_notMem hw,mul_zero]; positivity
  have hp := (integral_mono (hbi.const_mul (R^4)) hi hdom).trans hv
  rw [integral_const_mul,show (∫ w,B w ∂P)=P.real (badPair R x y) from integral_indicator_one hs,mul_comm] at hp
  exact (le_div_iff₀ (pow_pos hR _)).mpr hp

theorem event_cauchy {D : Ω → ℝ} (hD : MemLp D 2 P) (h₀ : ∀ w,0≤D w) {s : Set Ω} (hs : MeasurableSet s) :
    (∫ w in s,D w ∂P) ≤ Real.sqrt (∫ w,(D w)^2 ∂P)*Real.sqrt (P.real s) := by
  let B := s.indicator (fun _ ↦ (1:ℝ))
  have hB : MemLp B 2 P := (memLp_const 1).indicator hs.nullMeasurableSet
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=P) (p:=2) (q:=2) (by constructor <;> norm_num)
    (Eventually.of_forall h₀) (Eventually.of_forall (fun w ↦ show 0≤B w from indicator_nonneg (fun _ _ ↦ zero_le_one) w))
    (by simpa using hD) (by simpa using hB)
  have hprod : (fun w ↦ D w*B w)=s.indicator D := by ext w; by_cases h : w∈s <;> simp [h,B]
  have he (w) : (B w)^2 = B w := by by_cases h : w∈s <;> simp [h,B]
  rw [hprod,integral_indicator hs] at hc
  simp only [Real.rpow_two,he,show (∫ w,B w ∂P)=P.real s from integral_indicator_one hs] at hc
  simpa only [Real.sqrt_eq_rpow] using hc

theorem discarded_increment {R V L : ℝ} (hR : 0<R) (hL : 0≤L)
    {x y : Ω → Euc d} (hx : Measurable x) (hy : Measurable y)
    (hi : Integrable (fun w ↦ ‖x w‖^4 + ‖y w‖^4) P) (hv : (∫ w,‖x w‖^4+‖y w‖^4 ∂P)≤V)
    {D : Ω → ℝ} (hD : MemLp D 2 P) (h₀ : ∀ w,0≤D w) (h2 : (∫ w,(D w)^2 ∂P)≤L^2) :
    (∫ w in badPair R x y,D w ∂P) ≤ L*Real.sqrt V/R^2 := by
  have hb := badPair_markov hR hx hy hi hv
  have hV : 0≤V := (integral_nonneg (fun w ↦ add_nonneg (by positivity) (by positivity))).trans hv
  have h := (event_cauchy hD h₀ (badPair_measurable hx hy R)).trans
    (mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_sq hL,Real.sqrt_div hV,show R^4=(R^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),mul_div_assoc'] at h
  exact h
end LastIterate.Refinement
