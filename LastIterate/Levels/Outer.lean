module

public import LastIterate.Levels.OuterData

/-! Probability of an early visit to a high forecast level. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem probReal_upper_of_quarter_moment {U : Ω → ℝ} (h₀ : ∀ w,0≤U w) {v t : ℝ} (hv : 0<v)
    (ht : 0<t) (hi : Integrable (fun w ↦ (U w)^v) P) (hI : (∫ w, (U w)^v ∂P) ≤ (t/4)^v) :
    P.real {w | t≤U w} ≤ exp (-v) := by
  have hm := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun w ↦ rpow_nonneg (h₀ w) v)
    hi (t^v)).trans hI
  have hsub : {w | t≤U w} ⊆ {w | t^v≤(U w)^v} := fun w hw ↦ rpow_le_rpow ht.le hw hv.le
  have h4 : 1 ≤ log (4:ℝ) := by
    rw [show (4:ℝ)=2^(2:ℕ) by norm_num,log_pow]
    have hh := one_sub_inv_le_log_of_pos (by norm_num : 0<(2:ℝ))
    norm_num at hh ⊢
    linarith
  have hsmall : (1/4:ℝ)^v ≤ exp (-v) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<1/4),one_div,log_inv]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right h4 hv.le]
  refine (measureReal_mono (μ := P) hsub).trans ?_
  apply (le_of_mul_le_mul_left ?_ (rpow_pos_of_pos ht v))
  refine hm.trans ?_
  rw [show t/4=t*(1/4) by ring,mul_rpow ht.le (by norm_num : (0:ℝ)≤1/4)]
  exact mul_le_mul_of_nonneg_left hsmall (rpow_nonneg ht.le _)

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- Manuscript Lemma orbit:outer. The event is written as an existential
over the finite interval, equivalently as that interval's maximum. -/
theorem FiniteSampleRun.orbit_outer
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hconv : Convex ℝ H) (hclosed : IsClosed H) (hη : 0<η) (hn : 0<n)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let A := 2/(η*sqrt n)
    ∀ L : ℝ, 1000000000000000*(1+A^2)≤L →
      P.real {w | ∃ s ≤ n-outerCutoff n A, 2*L≤forecastValue o hη W n s w} ≤
        exp (-L/1000000000000) := by
  intro o A L hL
  let K := outerCutoff n A
  let M := forecastVariation o hη W n 0 (n-K)
  let v := L/1000000000000
  have hA : 0≤A := by dsimp [A];positivity
  have hv : 2≤v := by dsimp [v]; nlinarith only [hL,sq_nonneg A]
  have hv' : 0<v := by linarith
  have hL' : 0<L := by nlinarith only [hL,sq_nonneg A]
  obtain ⟨hK,hKn,hlog⟩ := outerCutoff_bounds hn hA
  have hR₀ w : 0≤scaledResidual o η n (W 0 w) := by
    dsimp [scaledResidual]
    rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hn) hη)]
    positivity
  have hR w : scaledResidual o η n (W 0 w)≤A := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have ht := mul_pos (Nat.cast_pos.mpr hn : 0<(n:ℝ)) hη
    rw [o.proxDisplacement_eq ht]
    exact hdiam _ (W 0 w).2 _ (o.prox_spec ht _).1
  have hlog' : log ((n:ℝ)/K) ≤ 1+8*A := by
    have h₁ := log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    have h₂ := log_le_sub_one_of_pos (by linarith : 0<1+A)
    linarith only [hlog,h₁,h₂]
  have hroot : sqrt v*A ≤ (v+A^2)/2 := by nlinarith only [sq_nonneg (sqrt v-A),sq_sqrt hv'.le]
  have hcost : 5000000000*(1+log ((n:ℝ)/K)+v+sqrt v*A) ≤ L/4 := by
    have hL'' : 1000000000000000*(1+A^2)≤L := hL
    have he : v=L/1000000000000 := rfl
    nlinarith only [hlog',hroot,hL'',he,sq_nonneg (A-1),sq_nonneg A]
  have hm := run.variation_residual_window p o hη hK hKn (s := 0) (by simp) hv
  simp only [Nat.zero_add] at hm
  have hlog₀ := log_nonneg ((one_le_div (Nat.cast_pos.mpr hK)).mpr (Nat.cast_le.mpr hKn) :
    1≤(n:ℝ)/K)
  have hm' : P[fun w ↦ (M w)^v | run.filtration 0] ≤ᵐ[P] fun _ ↦ (L/4)^v := by
    refine hm.trans (Filter.Eventually.of_forall fun w ↦ ?_)
    apply rpow_le_rpow (by positivity [hR₀ w]) _ hv'.le
    refine le_trans ?_ hcost
    gcongr
    exact hR w
  have hInt := integral_mono_ae integrable_condExp (integrable_const _) hm'
  rw [integral_condExp (run.filtration.le 0),integral_const,probReal_univ,one_smul] at hInt
  have hMi := integrable_bounded_rpow (run.forecastVariation_measurable p o hη n (s := 0)
    (h := n-K) (by omega)) (forecastVariation_nonneg o hη W n 0 (n-K))
    ((run.forecastVariation_cap p o hη).mono fun _ hw ↦ hw 0 (n-K) (by omega)) hv'.le
  have hprob := probReal_upper_of_quarter_moment (forecastVariation_nonneg o hη W n 0 (n-K)) hv' hL' hMi hInt
  have hsub : {w | ∃ s ≤ n-K, 2*L≤forecastValue o hη W n s w} ⊆ {w | L≤M w} := by
    rintro w ⟨s,hs,hh⟩
    have hinit := forecast_initial_cap o hη W hn hdiam w
    change forecastValue o hη W n 0 w≤A^2/2 at hinit
    have hsup : |forecastValue o hη W n (0+s) w-forecastValue o hη W n 0 w| ≤ M w :=
      Finset.le_sup' (fun i ↦ |forecastValue o hη W n (0+i) w-forecastValue o hη W n 0 w|)
        (s := Finset.range (n-K+1)) (by simpa using hs)
    rw [Nat.zero_add] at hsup
    change L≤M w
    nlinarith only [hh,hinit,hL,hsup,le_abs_self (forecastValue o hη W n s w-forecastValue o hη W n 0 w),
      sq_nonneg A]
  simpa [v,neg_div] using (measureReal_mono (μ := P) hsub).trans hprob

end LastIterate
