module
public import LastIterate.Refinement.Discard
public import LastIterate.Refinement.ResponseMass
/-! Conditional Markov and event Cauchy--Schwarz at a possibly random
grid opening: moment hypotheses are needed only on its reveal cell.
The threshold event itself need not be measurable at the opening. -/
public section
namespace LastIterate.Refinement
open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

theorem conditional_badPair {R : ℝ} (hR : 0<R) {x y : Ω → Euc d} (hx : Measurable x) (hy : Measurable y)
    (hi : Integrable (fun w ↦ ‖x w‖^4+‖y w‖^4) P) (m : MeasurableSpace Ω) :
    let B := (badPair R x y).indicator (fun _ ↦ (1:ℝ))
    ∀ᵐ w ∂P,P[B | m] w ≤ P[fun v ↦ ‖x v‖^4+‖y v‖^4 | m] w/R^4 := by
  intro B
  let := mΩ
  have hB : Integrable B P := (integrable_const _).indicator (badPair_measurable hx hy R)
  have hdom w : R^4*B w≤‖x w‖^4+‖y w‖^4 := by
    by_cases h : w∈badPair R x y
    · rw [show B w=1 from indicator_of_mem h _,mul_one]
      rcases h with h|h
      · exact (pow_le_pow_left₀ hR.le h.le 4).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_left₀ hR.le h.le 4).trans (le_add_of_nonneg_left (by positivity))
    · simp only [B,indicator_of_notMem h,mul_zero]; positivity
  have hm := condExp_mono (m:=m) (hB.smul (R^4)) hi (.of_forall hdom)
  filter_upwards [hm,condExp_smul (μ:=P) (R^4) B m] with w h1 h2
  rw [h2,Pi.smul_apply,smul_eq_mul,mul_comm] at h1
  exact (le_div_iff₀ (pow_pos hR _)).mpr h1

theorem conditional_event_cauchy {D : Ω → ℝ} (hD : MemLp D 2 P) {A : Set Ω} (hA : MeasurableSet A)
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (m : MeasurableSpace Ω) (E : Set Ω) :
    let B := A.indicator (fun _ ↦ (1:ℝ))
    (∀ᵐ w ∂P,w∈E → P[B | m] w≤v^2) → (∀ᵐ w ∂P,w∈E → P[fun t ↦ (D t)^2 | m] w≤u^2) →
    ∀ᵐ w ∂P,w∈E → P[A.indicator D | m] w≤u*v := by
  intro B hb hd
  let := mΩ
  let Z w := D w^2
  let Q := A.indicator D
  have hB : Integrable B P := (integrable_const _).indicator hA
  have hQ : Integrable Q P := (hD.integrable (by norm_num)).indicator hA
  have hZ : Integrable Z P := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
  have hdom w : (2*u*v)*Q w≤(u^2 • B+v^2 • Z) w := by
    by_cases hw : w∈A
    · simp only [Q,B,Z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,indicator_of_mem hw,mul_one]
      nlinarith only [sq_nonneg (u-v*D w)]
    · simp only [Q,B,Z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,indicator_of_notMem hw,mul_zero,zero_add]; positivity
  have he := condExp_mono (m:=m) (hQ.smul (2*u*v)) ((hB.smul (u^2)).add (hZ.smul (v^2))) (.of_forall hdom)
  filter_upwards [he,condExp_smul (μ:=P) (2*u*v) Q m,condExp_add (hB.smul (u^2)) (hZ.smul (v^2)) m,
    condExp_smul (μ:=P) (u^2) B m,condExp_smul (μ:=P) (v^2) Z m,hb,hd] with w h0 h1 h2 h3 h4 h5 h6
  intro hw
  have hd' : P[Z | m] w≤u^2 := h6 hw
  rw [h1,Pi.smul_apply,smul_eq_mul,h2,Pi.add_apply,h3,Pi.smul_apply,smul_eq_mul,h4,Pi.smul_apply,smul_eq_mul] at h0
  apply (mul_le_mul_iff_right₀ (by positivity : 0<2*u*v)).mp
  change (2*u*v)*P[Q | m] w≤(2*u*v)*(u*v)
  nlinarith only [h0,mul_le_mul_of_nonneg_left (h5 hw) (sq_nonneg u),mul_le_mul_of_nonneg_left hd' (sq_nonneg v)]

theorem conditional_discard {R V L : ℝ} (hR : 0<R) (hV : 0<V) (hL : 0<L)
    {x y : Ω → Euc d} (hx : Measurable x) (hy : Measurable y)
    (hi : Integrable (fun w ↦ ‖x w‖^4+‖y w‖^4) P) {D : Ω → ℝ} (hD : MemLp D 2 P)
    (m : MeasurableSpace Ω) (E : Set Ω)
    (hfour : ∀ᵐ w ∂P,w∈E → P[fun t ↦ ‖x t‖^4+‖y t‖^4 | m] w≤V)
    (htwo : ∀ᵐ w ∂P,w∈E → P[fun t ↦ (D t)^2 | m] w≤L^2) :
    ∀ᵐ w ∂P,w∈E → P[(badPair R x y).indicator D | m] w ≤ L*sqrt V/R^2 := by
  let := mΩ
  have hc := conditional_badPair hR hx hy hi m
  have hV' : 0<sqrt V/R^2 := by positivity
  have hB : ∀ᵐ w ∂P,w∈E → P[(badPair R x y).indicator (fun _ ↦ (1:ℝ)) | m] w≤(sqrt V/R^2)^2 := by
    filter_upwards [hc,hfour] with w h e
    intro hw
    rw [div_pow,sq_sqrt hV.le,← pow_mul]
    exact h.trans (div_le_div_of_nonneg_right (e hw) (by positivity))
  have h := conditional_event_cauchy hD (badPair_measurable hx hy R) hL hV' m E hB htwo
  simpa only [mul_div_assoc] using h
end LastIterate.Refinement
