module

public import LastIterate.Localization.Ball
public import LastIterate.Normalization.Bounded

/-! Numerical cost of the localized ball and its actual exit tail. -/

public section
namespace LastIterate.Localization
open Set Real MeasureTheory

theorem localization_confidence_room {d n : ℕ} (hd : 0<d) (hn : 0<n) {δ η G D : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hη : 0<η) (hG : 0<G) (hD : 0≤D) :
    let a := 16*sqrt (log (exp 1/δ))
    let r := 2*D+a*(η*G)*sqrt n
    2≤a ∧ 0<r ∧ exp (-(9/512)*a^2)≤δ/2 ∧
      (2*r)^2/(n*η)+η*G^2*((d:ℝ)^2+d*sqrt d*log (exp 1*d/(δ/2))) ≤
      2050*(D^2/(n*η)+η*G^2*((d:ℝ)^2+d*sqrt d*log (exp 1*d/δ))) := by
  intro a r
  let T := log (exp 1/δ)
  let L := log (exp 1*d/δ)
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hn₀ : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have he := exp_pos (1:ℝ)
  have hT₁ : 1≤T := by dsimp only [T];rw [log_div he.ne' hδ.ne',log_exp];linarith only [log_nonpos hδ.le hδ'.le]
  have hD₁ : 1≤(d:ℝ)*sqrt d := one_le_mul_of_one_le_of_one_le hd₁ (by simpa using sqrt_le_sqrt hd₁)
  have hTL : T≤L := log_le_log (div_pos he hδ)
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right he.le hd₁) hδ.le)
  have hT : 0≤T := zero_le_one.trans hT₁
  have hasq : a^2=256*T := by change (16*sqrt T)^2=_;rw [mul_pow,sq_sqrt hT];norm_num
  have ha : 2≤a := by
    have hs : 1≤sqrt T := by simpa using sqrt_le_sqrt hT₁
    change 2≤16*sqrt T;linarith
  have hr : 0<r := by dsimp only [r];positivity
  have hex : exp (-(9/512)*a^2)≤δ/2 := by
    refine (exp_le_exp.mpr (show -(9/512)*a^2≤ -T by rw [hasq];linarith)).trans ?_
    rw [exp_neg,exp_log (div_pos he hδ),inv_div]
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith only [add_one_le_exp (1:ℝ)])
  have hLg : log (exp 1*d/(δ/2))≤2*L := by
    rw [show exp 1*d/(δ/2)=(exp 1*d/δ)*2 by ring,log_mul (by positivity) (by norm_num)]
    change L+log 2≤2*L
    linarith only [hT₁,hTL,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hsq : (2*r)^2≤32*D^2+8*a^2*(η*G)^2*n := by
    dsimp only [r]
    have heq : 8*a^2*(η*G)^2*n=8*(a*(η*G)*sqrt n)^2 := by
      linear_combination -(8*a^2*(η*G)^2)*sq_sqrt hn₀.le
    rw [heq]
    nlinarith only [sq_nonneg (2*D-a*(η*G)*sqrt n)]
  have hh : (2*r)^2/(n*η)≤32*(D^2/(n*η))+2048*η*G^2*T := by
    apply (div_le_iff₀ (mul_pos hn₀ hη)).mpr
    rw [hasq] at hsq
    refine hsq.trans_eq ?_
    field_simp;ring
  refine ⟨ha,hr,hex,?_⟩
  have HT : T≤d*sqrt d*L := hTL.trans (le_mul_of_one_le_left (hT.trans hTL) hD₁)
  have h₁ := mul_le_mul_of_nonneg_left hLg (show 0≤η*G^2*(d*sqrt d) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left HT (show 0≤2048*η*G^2 by positivity)
  change _≤2050*(D^2/(n*η)+η*G^2*((d:ℝ)^2+d*sqrt d*L))
  linarith only [hh,h₁,h₂,show 0≤D^2/(n*η) by positivity,show 0≤η*G^2*(d:ℝ)^2 by positivity]

end LastIterate.Localization

