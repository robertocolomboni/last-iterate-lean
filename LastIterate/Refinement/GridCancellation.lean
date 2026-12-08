module
public import LastIterate.Refinement.PredictableGrid
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Set Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} {G : Filtration ℕ mΩ}
variable {P : Measure Ω} [IsProbabilityMeasure P]

@[expose] noncomputable def motionStep (X : ℕ → Ω → Euc d) (t : ℕ) : Ω → Euc d := X t-X (t+1)
@[expose] noncomputable def innovation (G : Filtration ℕ mΩ) (P : Measure Ω) (X : ℕ → Ω → Euc d) (t : ℕ) :
    Ω → Euc d := P[motionStep X t | G t]-motionStep X t

omit [IsProbabilityMeasure P] in
theorem innovation_memLp (X : ℕ → Ω → Euc d) (hX : ∀ i≤n, MemLp (X i) 2 P) {t : ℕ} (ht : t<n) :
    MemLp (innovation G P X t) 2 P := by
  have hr : MemLp (motionStep X t) 2 P := (hX t ht.le).sub (hX (t+1) ht)
  exact (hr.condExp (m:=G t) (by norm_num)).sub hr
theorem innovation_centered (X : ℕ → Ω → Euc d) (hX : ∀ i≤n, MemLp (X i) 2 P) {t : ℕ} (ht : t<n) :
    P[innovation G P X t | G t] =ᵐ[P] 0 := by
  have hr : Integrable (motionStep X t) P := ((hX t ht.le).sub (hX (t+1) ht)).integrable (by norm_num)
  refine (condExp_sub (f:=P[motionStep X t | G t]) integrable_condExp hr (G t)).trans ?_
  rw [condExp_of_stronglyMeasurable (G.le t) stronglyMeasurable_condExp integrable_condExp,sub_self]

omit [IsProbabilityMeasure P] in
theorem signed_inner_integrable {v y : Ω → Euc d} (hv : MemLp v 2 P) (hy : MemLp y 2 P) :
    Integrable (fun w ↦ ⟪v w,y w⟫) P := (integrable_norm_iff (hv.aestronglyMeasurable.inner (𝕜:=ℝ) hy.aestronglyMeasurable)).mp
      (inner_abs_integrable hv hy)

theorem predictable_inner_centered {U : Ω → Euc d} (hU : MemLp U 2 P) (X : ℕ → Ω → Euc d)
    (hX : ∀ i≤n, MemLp (X i) 2 P) {t : ℕ} (ht : t<n) (hm : Measurable[G t] U) :
    P[fun w ↦ ⟪U w,innovation G P X t w⟫ | G t] =ᵐ[P] 0 := by
  have hξ := innovation_memLp (G:=G) X hX ht
  have h : P[fun w ↦ ⟪U w,innovation G P X t w⟫ | G t] =ᵐ[P] fun w ↦ ⟪U w,P[innovation G P X t | G t] w⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hm.stronglyMeasurable
    (signed_inner_integrable hU hξ) (hξ.integrable (by norm_num))
  filter_upwards [h,innovation_centered (G:=G) X hX ht] with w h₁ h₂
  simpa [h₂] using h₁

@[expose] noncomputable def runningWeight (N j : ℕ) : ℝ := min 1 (((j+1:ℕ):ℝ)/(((N+1)/2:ℕ):ℝ))
@[expose] noncomputable def noiseMean (G : Filtration ℕ mΩ) (P : Measure Ω) (X : ℕ → Ω → Euc d)
    (n N : ℕ) (w : Ω) : Euc d :=
  (Real.sqrt N)⁻¹ • ∑ j ∈ range N,(runningWeight N j) • innovation G P X (n-N+j) w

namespace GridRecords
theorem stopped_term_zero (J : GridRecords G n) (X : ℕ → Ω → Euc d)
    (hXm : ∀ i≤n,Measurable[G i] (X i)) (hX : ∀ i≤n, MemLp (X i) 2 P)
    (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w : WithTop ℕ)))
    (hstart : ∀ s w M,M∈J.grid s w → τ w≤s) (N t : ℕ) (ht : n-N≤t) (htn : t<n)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ w in A,⟪J.pastVector X N w,innovation G P X t w⟫ ∂P)=0 := by
  let a := n-N
  let T := {w | (τ w : WithTop ℕ)≤(a:ℕ)}
  let Y w := ⟪J.pastVector X N w,innovation G P X t w⟫
  have hAT : MeasurableSet[G t] (A∩T) := G.mono ht _ (hA.2 a)
  have hi : Integrable Y P := signed_inner_integrable (J.pastVector_memLp X hX N) (innovation_memLp X hX htn)
  have he := predictable_inner_centered (J.pastVector_memLp X hX N) X hX htn ((J.pastVector_measurable X hXm N).mono (G.mono ht) le_rfl)
  have hzero : (∫ w in A∩T,Y w ∂P)=0 := by
    rw [← setIntegral_condExp (G.le t) hi hAT]
    simpa only [Pi.zero_apply,integral_zero] using integral_congr_ae (ae_restrict_of_ae he)
  have hYeq : A.indicator Y=(A∩T).indicator Y := by
    ext w
    by_cases ha : w∈A <;> by_cases hh : w∈T
    all_goals simp [ha,hh]
    have hτw : n-N<τ w := by simpa [T,a,not_le] using hh
    simp [Y,J.pastVector_zero_before X hstart N w hτw]
  change (∫ w in A,Y w ∂P)=0
  rwa [← integral_indicator (hτ.measurableSpace_le _ hA),hYeq,integral_indicator (G.le t _ hAT)]

/-- The actual lag-weighted sum has zero conditional inner product against
the entire predictable earlier-row vector at any initial stopping history. -/
theorem stopped_grid_cancellation (J : GridRecords G n) (X : ℕ → Ω → Euc d)
    (hXm : ∀ i≤n,Measurable[G i] (X i)) (hX : ∀ i≤n, MemLp (X i) 2 P)
    (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w : WithTop ℕ)))
    (hstart : ∀ s w M,M∈J.grid s w → τ w≤s) (N : ℕ) (hN : N≤n) :
    P[fun w ↦ ⟪J.pastVector X N w,noiseMean G P X n N w⟫ | hτ.measurableSpace] =ᵐ[P] 0 := by
  let f j w := ⟪J.pastVector X N w,innovation G P X (n-N+j) w⟫
  let c j := (Real.sqrt N)⁻¹*runningWeight N j
  have heq (w) : ⟪J.pastVector X N w,noiseMean G P X n N w⟫ = ∑ j ∈ range N,c j*f j w := by
    simp [noiseMean,real_inner_smul_right,inner_sum,mul_sum,c,f,mul_assoc]
  have hfi j (hj : j∈Finset.range N) : Integrable (f j) P :=
    signed_inner_integrable (J.pastVector_memLp X hX N) (innovation_memLp X hX (by have := Finset.mem_range.mp hj; omega))
  simp_rw [heq]
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (integrable_finsetSum _ (fun j hj ↦ (hfi j hj).const_mul (c j)))
    (fun _ _ _ ↦ integrable_zero _ _ _) _ stronglyMeasurable_zero.aestronglyMeasurable
  intro A hA _
  rw [integral_finsetSum _ (fun j hj ↦ ((hfi j hj).const_mul (c j)).integrableOn)]
  simp only [Pi.zero_apply,integral_zero]
  symm; apply sum_eq_zero; intro j hj
  rw [integral_const_mul,show (∫ w in A,f j w ∂P)=0 from J.stopped_term_zero X hXm hX τ hτ hstart N _ (by omega)
    (by have := Finset.mem_range.mp hj; omega) hA,mul_zero]
end GridRecords
end LastIterate.Refinement
