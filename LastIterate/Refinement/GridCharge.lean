module
public import LastIterate.Refinement.Discard
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open MeasureTheory Finset Set Filter
open scoped BigOperators RealInnerProductSpace Classical
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The source tests the later row at the earlier average. The ratio in the
result is a consequence of grid spacing and total averaging weight. -/
theorem adjacent_row (f : Euc d → ℝ) {x center v y : Euc d} {a b weight R H K C E : ℝ}
    (hb : 0<b) (hwt : b/2≤weight) (hsep : Real.sqrt a ≤ R*Real.sqrt b)
    (hv : x-center=Real.sqrt a • v) (hupper : f center≤H+C)
    (hlower : K+⟪(Real.sqrt b/weight) • y,center-x⟫-E ≤ f center) :
    K-H≤C+E+2*R*|⟪v,y⟫| := by
  have hw : 0<weight := by linarith
  have hr : 0≤R := by by_contra! h; have := mul_neg_of_neg_of_pos h (Real.sqrt_pos.mpr hb); linarith [Real.sqrt_nonneg a]
  have hco : Real.sqrt b/weight*Real.sqrt a ≤ 2*R := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hw]
    calc
      _ ≤ Real.sqrt b*(R*Real.sqrt b) := mul_le_mul_of_nonneg_left hsep (Real.sqrt_nonneg _)
      _ = R*b := by nlinarith only [congrArg (R*·) (Real.sq_sqrt hb.le)]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hwt hr]
  have hc : center-x=-(Real.sqrt a • v) := by rw [← hv,neg_sub]
  rw [hc,inner_neg_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm v y] at hlower
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self ⟪v,y⟫) (mul_nonneg (div_nonneg (Real.sqrt_nonneg b) hw.le) (Real.sqrt_nonneg a))
  have h₂ := mul_le_mul_of_nonneg_right hco (abs_nonneg ⟪v,y⟫)
  linarith only [hlower,hupper,h₁,h₂]

omit [IsProbabilityMeasure P] in
theorem summand_integrable {N : ℕ} {S : ℕ → Set Ω} (hS : ∀ i,MeasurableSet (S i))
    {Z : ℕ → Ω → ℝ} (hZ : ∀ i∈range N,Integrable (Z i) P) : Integrable (selectedSum N S Z) P :=
  integrable_finsetSum _ (fun i hi ↦ (hZ i hi).indicator (hS i))

theorem selected_charge {N : ℕ} {R Y M V L A : ℝ} (hR : 0<R) (hL : 0≤L) (hd : 0<d)
    (v y : ℕ → Ω → Euc d) (hv : ∀ i,MemLp (v i) 2 P) (hy : ∀ i,MemLp (y i) 2 P)
    (hvm : ∀ i,Measurable (v i)) (hym : ∀ i,Measurable (y i))
    (S : ℕ → Set Ω) (hS : ∀ i,MeasurableSet (S i)) (hN : ∀ i, (S i).Nonempty → i+1<N)
    (H e : ℕ → Ω → ℝ) (he : ∀ i,Integrable (e i) P) (he₀ : ∀ i w,0≤e i w)
    (hD : ∀ i,MemLp (fun w ↦ H (i+1) w-H i w) 2 P) (hD₀ : ∀ i w,H i w≤H (i+1) w)
    (h2 : ∀ i<N,(∫ w,(H (i+1) w-H i w)^2 ∂P)≤L^2)
    (hi : ∀ i<N,Integrable (fun w ↦ ‖v i w‖^4 + ‖y (i+1) w‖^4) P)
    (h4 : ∀ i<N,(∫ w,‖v i w‖^4+‖y (i+1) w‖^4 ∂P)≤V)
    (f : Euc d → ℝ) (x : Ω → Euc d) (center : ℕ → Ω → Euc d)
    (lag weight C E : ℕ → Ω → ℝ)
    (hrow : ∀ i w,w∈S i →
      0<lag (i+1) w ∧ lag (i+1) w/2≤weight (i+1) w ∧
      Real.sqrt (lag i w) ≤ R*Real.sqrt (lag (i+1) w) ∧
      x w-center i w=Real.sqrt (lag i w) • v i w ∧ f (center i w) ≤ H i w+C i w ∧
      H (i+1) w+⟪(Real.sqrt (lag (i+1) w)/weight (i+1) w) • y (i+1) w,center i w-x w⟫-E (i+1) w ≤ f (center i w) ∧
      C i w+E (i+1) w≤e i w)
    (herr : (∫ w,selectedSum N S e w ∂P)≤ A)
    (hY : (∫ w,∑ k ∈ range N,‖y k w‖^2 ∂P) ≤ Y)
    (hM : (∫ w,∑ k ∈ range N,∑ j ∈ range k,|⟪v j w,y k w⟫| ∂P) ≤ M) :
    (∫ w,selectedSum N S (fun i u ↦ H (i+1) u-H i u) w ∂P) ≤
      A+N*(L*Real.sqrt V/R^2)+2*R*(R*Real.sqrt (2*d*Real.log (1+N/d))*Real.sqrt (Y+M)) := by
  let D i w := H (i+1) w-H i w
  let B i := badPair R (v i) (y (i+1))
  let Z i w := |⟪truncate R (v i w),truncate R (y (i+1) w)⟫|
  have hBi i : MeasurableSet (B i) := badPair_measurable (hvm i) (hym _) _
  have hDi i : Integrable (D i) P := (hD i).integrable (by norm_num)
  have hZi i : Integrable (Z i) P := by
    apply (integrable_const (R^2)).mono'
    · exact (((trunc_measurable R).comp (hvm i)).aestronglyMeasurable.inner (𝕜:=ℝ) ((trunc_measurable R).comp (hym (i+1))).aestronglyMeasurable).norm
    · exact .of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (abs_real_inner_le_norm _ _).trans (by rw [sq]; gcongr <;> exact norm_truncate_le hR.le _)
  have hZ := expected_consecutive_pairs hR hd v y hv hy S hS hN hY hM
  have hbad i (hi' : i<N) : (∫ w,(B i).indicator (D i) w ∂P)≤L*Real.sqrt V/R^2 := by
    rw [integral_indicator (hBi i)]
    exact discarded_increment hR hL (hvm i) (hym _) (hi i hi') (h4 i hi') (hD i) (fun w ↦ sub_nonneg.mpr (hD₀ i w)) (h2 i hi')
  have hbi i : Integrable ((B i).indicator (D i)) P := (hDi i).indicator (hBi i)
  have hsel := summand_integrable (N:=N) hS (fun i _ ↦ hZi i)
  have hpt (w) : selectedSum N S D w ≤ selectedSum N S e w +
      (∑ i ∈ range N,(B i).indicator (D i) w) + 2*R*selectedSum N S Z w := by
    simp only [selectedSum,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro i _
    by_cases hs : w∈S i
    · simp only [indicator_of_mem hs]
      by_cases hb : w∈B i
      · rw [indicator_of_mem hb]
        have hn : 0≤2*R*Z i w := mul_nonneg (by positivity) (abs_nonneg _)
        linarith only [he₀ i w,hn]
      · rw [indicator_of_notMem hb,add_zero]
        have hnn : ‖v i w‖≤R ∧ ‖y (i+1) w‖≤R := by simpa [B,badPair,not_or] using hb
        obtain ⟨hb',hw,hs',hdisp,hupper,hlower,he'⟩ := hrow i w hs
        have hret := (adjacent_row f hb' hw hs' hdisp hupper hlower).trans (add_le_add_left he' _)
        simpa [D,Z,truncate,hnn.1,hnn.2] using hret
    · simp only [indicator_of_notMem hs,mul_zero,zero_add,add_zero]
      exact indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (hD₀ _ _)) _
  have hm := integral_mono (summand_integrable hS (fun i _ ↦ hDi i))
    (((summand_integrable hS (fun i _ ↦ he i)).add (integrable_finsetSum _ (fun i _ ↦ hbi i))).add (hsel.const_mul (2*R))) hpt
  simp only [Pi.add_apply] at hm
  have hpart : Integrable (fun w ↦ selectedSum N S e w + ∑ i ∈ range N,(B i).indicator (D i) w) P :=
    (summand_integrable (N:=N) hS (fun i _ ↦ he i)).add (integrable_finsetSum (range N) (fun i _ ↦ hbi i))
  rw [integral_add hpart (hsel.const_mul (2*R)),
    integral_add (summand_integrable (N:=N) hS (fun i _ ↦ he i)) (integrable_finsetSum (range N) (fun i _ ↦ hbi i)),
    integral_finsetSum _ (fun i _ ↦ hbi i),integral_const_mul] at hm
  have hsumb : (∑ i ∈ range N,∫ w,(B i).indicator (D i) w ∂P)≤N*(L*Real.sqrt V/R^2) := by
    simpa using sum_le_sum (s:=range N) (fun i hi' ↦ hbad i (mem_range.mp hi'))
  exact hm.trans (add_le_add (add_le_add herr hsumb) (mul_le_mul_of_nonneg_left hZ (by positivity)))
end LastIterate.Refinement
