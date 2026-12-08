module

public import LastIterate.Localization.Confidence

/-! A layer-cake second moment from a linear exponential tail. We bound
the squared positive part by integrating exp(-sqrt(t)); the integrable
majorant 25/(1+t²) follows from the fourth exponential Taylor term. -/

public section
namespace LastIterate.Localization
open Set Real Filter MeasureTheory

theorem exp_neg_sqrt_bound {t : ℝ} (ht : 0≤t) : exp (-sqrt t)≤25*(1+t^2)⁻¹ := by
  have he := pow_div_factorial_le_exp (sqrt t) (sqrt_nonneg _) 4
  norm_num [show sqrt t^4=t^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt ht]] at he
  have he₁ : 1≤exp (sqrt t) := (by simpa only [exp_zero] using exp_le_exp.mpr (sqrt_nonneg t))
  rw [exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [he,he₁])

theorem square_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hm : Measurable X) (hX : ∀ w,0≤X w) {M B : ℝ} (hB : 0<B) (hM : ∀ᵐ w ∂P,X w≤M)
    (htail : ∀ v : ℝ,0<v → P.real {w | B*(1+v)<X w}≤exp (-v)) :
    Integrable (fun w ↦ (X w)^2) P ∧ sqrt (∫ w,(X w)^2 ∂P)≤sqrt (2*(1+25*(π/2)))*B := by
  let Y := fun w ↦ max (X w/B-1) 0
  have hY w : 0≤Y w := le_max_right .. 
  have ym : Measurable Y := ((hm.div_const B).sub_const 1).max measurable_const
  have xi : Integrable (fun w ↦ (X w)^2) P := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (M^2) ?_
    filter_upwards [hM] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (X w))]
    exact pow_le_pow_left₀ (hX w) hw 2
  have yi : Integrable (fun w ↦ (Y w)^2) P := by
    refine Integrable.of_bound (ym.pow_const 2).aestronglyMeasurable ((max (M/B-1) 0)^2) ?_
    filter_upwards [hM] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hY w) (max_le_max (sub_le_sub_right (div_le_div_of_nonneg_right hw hB.le) 1) le_rfl) _
  have yb : ∫ w,(Y w)^2 ∂P≤25*(π/2) := by
    rw [yi.integral_eq_integral_meas_lt (.of_forall fun w ↦ sq_nonneg (Y w))]
    calc _ ≤ ∫ t in Ioi (0:ℝ), 25*(1+t^2)⁻¹ := by
           apply integral_mono_of_nonneg (.of_forall (fun _ ↦ measureReal_nonneg)) ((integrable_inv_one_add_sq.const_mul 25).integrableOn)
           filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
           have ht' : 0<t := ht
           refine ((measureReal_mono ?_).trans (htail (sqrt t) (sqrt_pos.mpr ht'))).trans (exp_neg_sqrt_bound ht'.le)
           intro w hw
           have hlt : sqrt t<Y w := by
             have hh : t<(Y w)^2 := hw
             nlinarith only [hh,sq_sqrt ht'.le,hY w,sqrt_nonneg t,sq_nonneg (sqrt t-Y w)]
           have hlt' := (lt_max_iff.mp hlt).resolve_right (not_lt.mpr (sqrt_nonneg t))
           change sqrt t<X w/B-1 at hlt'
           have hdiv := (lt_div_iff₀ hB).mp (show 1+sqrt t<X w/B by linarith only [hlt'])
           change B*(1+sqrt t)<X w
           linarith only [hdiv]
         _ = _ := by rw [integral_const_mul,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero]
  have hdom w : (X w)^2≤2*B^2*(1+(Y w)^2) := by
    have hy : X w/B-1≤Y w := le_max_left ..
    have hh := (div_le_iff₀ hB).mp (show X w/B≤1+Y w by linarith)
    have hpow := pow_le_pow_left₀ (hX w) hh 2
    nlinarith only [hpow,mul_nonneg (sq_nonneg B) (sq_nonneg (Y w-1))]
  have ih := integral_mono_ae xi (((integrable_const (1:ℝ)).add yi).const_mul (2*B^2)) (.of_forall hdom)
  change (∫ w,(X w)^2 ∂P)≤∫ w,2*B^2*(1+(Y w)^2) ∂P at ih
  rw [integral_const_mul,integral_add (integrable_const _) yi,integral_const,probReal_univ,one_smul] at ih
  have fin : (∫ w,(X w)^2 ∂P)≤(2*(1+25*(π/2)))*B^2 :=
    ih.trans (by linarith only [mul_le_mul_of_nonneg_left yb (show 0≤2*B^2 by positivity)])
  refine ⟨xi,(sqrt_le_sqrt fin).trans_eq ?_⟩
  rw [sqrt_mul (by positivity),sqrt_sq hB.le]

end LastIterate.Localization

