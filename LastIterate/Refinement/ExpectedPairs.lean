module
public import LastIterate.Refinement.TruncatedPairs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators RealInnerProductSpace Classical
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem square_mean_le {f : Ω → ℝ} (h : MemLp f 2 P) :
    (∫ w,f w ∂P)^2 ≤ ∫ w,(f w)^2 ∂P := by
  have hv := variance_nonneg f P
  rw [variance_eq_sub h] at hv
  exact sub_nonneg.mp hv

omit [IsProbabilityMeasure P] in
theorem inner_abs_integrable {v y : Ω → Euc d} (hv : MemLp v 2 P) (hy : MemLp y 2 P) :
    Integrable (fun w ↦ |⟪v w,y w⟫|) P := by
  apply (hv.norm.integrable_mul hy.norm).mono'
  · exact (hv.aestronglyMeasurable.inner (𝕜:=ℝ) hy.aestronglyMeasurable).norm
  · exact Filter.Eventually.of_forall fun w ↦ by simpa using abs_real_inner_le_norm (v w) (y w)

theorem trunc_measurable (R : ℝ) : Measurable (truncate (d:=d) R) := by
  exact measurable_id.ite (measurableSet_le measurable_norm measurable_const) measurable_const

@[expose] noncomputable def selectedSum (N : ℕ) (S : ℕ → Set Ω) (Z : ℕ → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ i ∈ range N,(S i).indicator (Z i) w

omit [MeasurableSpace Ω] in
theorem selectedSum_eq (N : ℕ) (S : ℕ → Set Ω) (Z : ℕ → Ω → ℝ) (w : Ω) :
    selectedSum N S Z w=∑ i ∈ (range N).filter (fun i ↦ w∈S i),Z i w := by
  classical
  simp [selectedSum,sum_filter,Set.indicator_apply]

theorem expected_consecutive_pairs {N : ℕ} {R Y M : ℝ} (hR : 0<R) (hd : 0<d)
    (v y : ℕ → Ω → Euc d) (hv : ∀ i,MemLp (v i) 2 P) (hy : ∀ i,MemLp (y i) 2 P)
    (S : ℕ → Set Ω) (hS : ∀ i,MeasurableSet (S i)) (hN : ∀ i, (S i).Nonempty → i+1<N)
    (hY : (∫ w,∑ k ∈ range N,‖y k w‖^2 ∂P) ≤ Y)
    (hM : (∫ w,∑ k ∈ range N,∑ j ∈ range k,|⟪v j w,y k w⟫| ∂P) ≤ M) :
    (∫ w,selectedSum N S (fun i u ↦ |⟪truncate R (v i u),truncate R (y (i+1) u)⟫|) w ∂P) ≤
      R*Real.sqrt (2*d*Real.log (1+N/d))*Real.sqrt (Y+M) := by
  classical
  let X := selectedSum N S (fun i u ↦ |⟪truncate R (v i u),truncate R (y (i+1) u)⟫|)
  let W w := crossMass (fun i ↦ v i w) (fun i ↦ y i w) N
  let L : ℝ := 2*d*Real.log (1+N/d)
  have hL : 0≤L := by dsimp [L]; apply mul_nonneg (by positivity); apply Real.log_nonneg; linarith [div_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) (Nat.cast_nonneg d)]
  have hWi : Integrable W P := by
    apply integrable_finsetSum; intro k _
    apply Integrable.add
    · exact (memLp_two_iff_integrable_sq_norm (hy k).aestronglyMeasurable).mp (hy k)
    · exact integrable_finsetSum _ (fun j _ ↦ inner_abs_integrable (hv j) (hy k))
  have hWm : (∫ w,W w ∂P)≤ Y+M := by
    have eq (w) : W w = (∑ k ∈ range N,‖y k w‖^2) + ∑ k ∈ range N,∑ j ∈ range k, |⟪v j w,y k w⟫| := by
      simp [W,crossMass,rowMass,sum_add_distrib]
    simp_rw [eq]
    rw [integral_add (integrable_finsetSum _ (fun k _ ↦ (memLp_two_iff_integrable_sq_norm (hy k).aestronglyMeasurable).mp (hy k)))
      (integrable_finsetSum _ (fun k _ ↦ integrable_finsetSum _ (fun j _ ↦ inner_abs_integrable (hv j) (hy k))))]
    exact add_le_add hY hM
  have hw (w) : 0≤W w := crossMass_nonneg _ _ _
  have hx (w) : 0≤X w := by dsimp [X]; rw [selectedSum_eq]; positivity
  have hb (w) : X w ≤ Real.sqrt L * Real.sqrt (R^2 * W w) := by
    dsimp [X]; rw [selectedSum_eq]
    exact consecutive_pairs hR hd (fun i ↦ v i w) (fun i ↦ y i w) _ _ (fun i hi ↦ hN i ⟨w,(mem_filter.mp hi).2⟩)
  have hsq (w) : (X w)^2 ≤ (L*R^2)*W w := by
    have h := pow_le_pow_left₀ (hx w) (hb w) 2
    rwa [mul_pow,Real.sq_sqrt hL,Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hw w)),← mul_assoc] at h
  have hmX : AEStronglyMeasurable X P := by
    change AEStronglyMeasurable (fun w ↦ ∑ i ∈ range N,(S i).indicator _ w) P
    simp only [← Finset.sum_apply]
    apply Finset.aestronglyMeasurable_sum; intro i _
    apply AEStronglyMeasurable.indicator _ (hS i)
    exact (((trunc_measurable R).comp_aemeasurable (hv i).aemeasurable).aestronglyMeasurable.inner (𝕜:=ℝ)
      ((trunc_measurable R).comp_aemeasurable (hy (i+1)).aemeasurable).aestronglyMeasurable).norm
  have hiX : Integrable (fun w ↦ (X w)^2) P :=
    (hWi.const_mul (L*R^2)).mono' (hmX.pow 2) (.of_forall fun w ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsq w)
  have hXS := (square_mean_le ((memLp_two_iff_integrable_sq hmX).mpr hiX)).trans
    (integral_mono hiX (hWi.const_mul (L*R^2)) hsq)
  rw [integral_const_mul] at hXS
  have hm := mul_le_mul_of_nonneg_left hWm (mul_nonneg hL (sq_nonneg R))
  have hroot := Real.le_sqrt_of_sq_le (hXS.trans hm)
  rwa [Real.sqrt_mul (mul_nonneg hL (sq_nonneg R)),Real.sqrt_mul hL,Real.sqrt_sq hR.le,mul_comm (Real.sqrt L)] at hroot
end LastIterate.Refinement
