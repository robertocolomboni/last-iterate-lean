module

public import LastIterate.Cross.BadStarts
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Confidence-to-mean consequence used at the end of cross:pac. This
implication is not an assertion that the crossing probability theorem
has been completed. -/

public section
namespace LastIterate.Cross
open Set Filter Real MeasureTheory

theorem mean_le_of_linear_exponential_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hi : Integrable X P) {base rate : ℝ} (hr : 0<rate)
    (htail : ∀ v : ℝ, 0<v → P.real {w | base+rate*v<X w}≤exp (-v)) :
    ∫ w, X w ∂P ≤ base+rate := by
  let Y := fun w ↦ max ((X w-base)/rate) 0
  have hY : Integrable Y P := ((hi.sub (integrable_const base)).div_const rate).pos_part
  have hYi : ∫ w, Y w ∂P ≤ 1 := by
    rw [hY.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun w ↦ le_max_right ..)]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (integrableOn_exp_neg_Ioi 0) ?_).trans_eq integral_exp_neg_Ioi_zero
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have hpos : 0<t := ht
    refine (measureReal_mono (μ := P) ?_).trans (htail t hpos)
    intro w hw
    have hh := (lt_max_iff.mp (show t<max ((X w-base)/rate) 0 from hw)).resolve_right (not_lt.mpr hpos.le)
    have he := (lt_div_iff₀ hr).mp hh
    change base+rate*t<X w
    linarith only [he]
  have hb w : X w≤base+rate*Y w := by
    have hh := (div_le_iff₀ hr).mp (le_max_left ((X w-base)/rate) 0)
    change _≤base+rate*max _ _
    linarith only [hh]
  have hh := integral_mono_ae hi ((integrable_const base).add (hY.const_mul rate))
    (Filter.Eventually.of_forall hb)
  change (∫ w, X w ∂P)≤∫ w, base+rate*Y w ∂P at hh
  rw [integral_add (integrable_const _) (hY.const_mul rate),integral_const,probReal_univ,one_smul,
    integral_const_mul] at hh
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hYi hr.le])

/-- The literal confidence rate, including its log(d) at constant
confidence, gives a universal numerical constant times A²+d². -/
theorem mean_of_cross_confidence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hi : Integrable X P) {A C : ℝ} (hC : 0<C) {d : ℕ} (hd : 0<d)
    (hprob : ∀ δ : ℝ, 0<δ → δ<1 →
      P.real {w | C*(A^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ))<X w} ≤ δ) :
    ∫ w, X w ∂P ≤ 5*C*(A^2+(d:ℝ)^2) := by
  let D := (d:ℝ)*sqrt d
  let B := C*(A^2+(d:ℝ)^2+D*(1+log d))
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hD : 0<D := mul_pos hd' (sqrt_pos.mpr hd')
  have ht v (hv : 0<v) : P.real {w | B+(C*D)*v<X w}≤exp (-v) := by
    have hh := hprob (exp (-v)) (exp_pos _) (by simpa using exp_lt_one_iff.mpr (neg_lt_zero.mpr hv))
    rw [log_div (mul_pos (exp_pos _) hd').ne' (exp_pos _).ne',log_mul (exp_pos _).ne' hd'.ne',log_exp,log_exp] at hh
    have he : B+(C*D)*v = C*(A^2+(d:ℝ)^2+((d:ℝ)*sqrt d)*(1+log d- -v)) := by dsimp [B,D];ring
    rwa [he]
  have hmean := mean_le_of_linear_exponential_tail hi (mul_pos hC hD) ht
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hlog : log (d:ℝ)≤2*sqrt d := by
    have h := log_le_rpow_div hd'.le (by norm_num : (0:ℝ)<1/2)
    rw [← sqrt_eq_rpow] at h
    linarith only [h]
  have hroot : 1≤sqrt (d:ℝ) := by simpa using sqrt_le_sqrt hd₁
  have h₁ : D≤(d:ℝ)^2 := by
    dsimp only [D]
    have hh : sqrt (d:ℝ)≤d := by nlinarith only [sq_sqrt hd'.le,mul_nonneg (sqrt_nonneg (d:ℝ)) (sub_nonneg.mpr hroot)]
    nlinarith only [mul_le_mul_of_nonneg_left hh hd'.le]
  have h₂ : D*log d≤2*(d:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_left hlog hD.le
    have hs := congrArg ((d:ℝ)*·) (sq_sqrt hd'.le)
    dsimp only [D] at hh ⊢
    nlinarith only [hh,hs]
  have h₃ : (A^2+(d:ℝ)^2+D*(1+log d))+D≤5*(A^2+(d:ℝ)^2) := by
    nlinarith only [h₁,h₂,sq_nonneg A]
  dsimp only [B] at hmean
  linarith only [hmean,mul_le_mul_of_nonneg_left h₃ hC.le]

end LastIterate.Cross
