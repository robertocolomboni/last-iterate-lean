module
public import LastIterate.Refinement.LevelScale

/-! Integrable majorants after dividing the crossing levels by their
natural scale. The factor d in the steep-slope union is paid by its
actual Gaussian exponent, not by assuming uniformity in d. -/
@[expose] public section
namespace LastIterate.Refinement
open Real LastIterate.Localization
theorem decay_neg {t : ℝ} (ht : 1≤t) : exp (-t)≤2*t^(-(3/2):ℝ) := by
  have ht₀ := zero_lt_one.trans_le ht
  have h := pow_div_factorial_le_exp t ht₀.le 2
  norm_num [Nat.factorial] at h
  have hp : exp (-t)≤2*t^(-(2:ℝ)) := by
    rw [exp_neg,rpow_neg ht₀.le,rpow_two,←div_eq_mul_inv,←one_div]
    apply (div_le_div_iff₀ (exp_pos _) (sq_pos_of_pos ht₀)).mpr
    linarith
  exact hp.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht (by norm_num)) (by norm_num))

theorem logarithmic_cut_error {S t d B A : ℝ} (hS : 1≤S) (hd : d≤S) (hA : A≤S)
    (hA₀ : 0≤A) (hd₀ : 0≤d) (hB : 0≤B) (ht : 1≤t) :
    (B*(1+d+log (1+S*t)+A)/(S*t))^2≤(8*B)^2*t^(-(3/2):ℝ) := by
  have hs₀ := zero_lt_one.trans_le hS
  have ht₀ := zero_lt_one.trans_le ht
  let p := t^(1/4:ℝ)
  have hp : 1≤p := one_le_rpow ht (by norm_num)
  have hl := log_le_log (show 0<1+S*t by positivity) (by nlinarith only [ht] : 1+S*t≤(1+S)*t)
  rw [log_mul (by positivity) ht₀.ne'] at hl
  have h₁ : log (1+S)≤S := by linarith only [log_le_sub_one_of_pos (by positivity : 0<1+S)]
  have h₂ := log_le_rpow_div ht₀.le (by norm_num : (0:ℝ)<1/4)
  change log t≤p/(1/4) at h₂
  have htotal : 1+d+log (1+S*t)+A≤8*(S*p) := by
    nlinarith only [hl,h₁,h₂,hd,hA,hS,hp,le_mul_of_one_le_right hs₀.le hp,
      le_mul_of_one_le_left (zero_le_one.trans hp) hS]
  have hpos : 0≤B*(1+d+log (1+S*t)+A)/(S*t) := by
    have := log_nonneg (by nlinarith only [mul_nonneg hs₀.le ht₀.le] : 1≤1+S*t); positivity
  have hq : B*(1+d+log (1+S*t)+A)/(S*t)≤(8*B)*(p/t) := by
    apply (div_le_iff₀ (mul_pos hs₀ ht₀)).mpr
    refine (mul_le_mul_of_nonneg_left htotal hB).trans_eq ?_
    field_simp
  have he : (p/t)^2=t^(-(3/2):ℝ) := by
    have hw : p/t=t^(-3/4:ℝ) := by
      rw [show (-3/4:ℝ)=(1/4:ℝ)-1 by norm_num,rpow_sub ht₀,rpow_one]
    rw [hw,←rpow_mul_natCast ht₀.le]; norm_num
  exact (pow_le_pow_left₀ hpos hq 2).trans_eq (by rw [mul_pow,he])

theorem gaussian_union_error {d t a : ℝ} (hd : 0≤d) (ht : 1≤t)
    (ha : d+1≤a) : 80*d*exp (-(a*t^2))≤160*t^(-(3/2):ℝ) := by
  have ht₀ := zero_lt_one.trans_le ht
  have h₁ : 1≤t^2 := one_le_pow₀ ht
  have h₂ : d+t≤a*t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg t),mul_le_mul_of_nonneg_left h₁ hd,
      mul_nonneg ht₀.le (sub_nonneg.mpr ht)]
  have hx : exp (-(a*t^2))≤exp (-d)*exp (-t) := by rw [←exp_add]; exact exp_le_exp.mpr (by linarith)
  have hdexp : d*exp (-d)≤1 := by rw [exp_neg,←div_eq_mul_inv]; exact (div_le_one (exp_pos _)).mpr (by linarith only [add_one_le_exp d])
  nlinarith only [mul_le_mul_of_nonneg_left hx (show 0≤80*d by positivity),
    mul_le_mul_of_nonneg_right hdexp (exp_nonneg (-t)),decay_neg ht]

end LastIterate.Refinement
