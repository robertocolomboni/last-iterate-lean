module
public import LastIterate.Refinement.SamplingRoom

/-! Uniformity at the lower endpoint L_0 and at every L above it.
The logarithm in the denominator of K_d cannot be silently dropped. -/
@[expose] public section
namespace LastIterate.Refinement
open Real LastIterate.Localization
theorem refine_log_square {d : ℕ} (hd : 0<d) : refineLog d^2≤16*sqrt d := by
  have h₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr h₀))
  rw [Real.log_sqrt (sqrt_nonneg _),Real.log_sqrt h₀.le] at h
  have he : refineLog d=1+log d := by dsimp [refineLog];rw [log_mul (exp_pos _).ne' h₀.ne',log_exp]
  have h' : refineLog d≤4*sqrt (sqrt d) := by rw [he]; linarith
  have hh := pow_le_pow_left₀ (zero_le_one.trans (refine_log hd).1) h' 2
  nlinarith only [hh,sq_sqrt (sqrt_nonneg (d:ℝ))]

theorem level_scale {S : ℝ} (hS : 1≤S) :
    ∃ T : ℝ,1≤T ∧ ∀ {d : ℕ},0<d → ∀ A L : ℝ, T*(1+A^2+dimPenalty d)≤L →
    S*(1+A^2+dimPenalty d)≤L ∧ 1≤L ∧
    S*(sqrt d*refineLog d)≤refineSpacing L d ∧ S*(1+log (1+L))≤refineSpacing L d := by
  let B := (1000*S)^2
  let V := S*(2*B+6)
  let T := 1000*V
  have hB : 1≤B := one_le_pow₀ (show 1≤1000*S by linarith) 
  have hV : S≤V := le_mul_of_one_le_right (zero_le_one.trans hS) (by linarith)
  have hT : V≤T := by dsimp [T];linarith
  refine ⟨T,hS.trans (hV.trans hT),?_⟩; intro d hd A L hL
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hℓ := (refine_log hd).1
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hdS : 1≤sqrt (d:ℝ) := one_le_sqrt.mpr hd₁
  have hk : 0≤dimPenalty d := div_nonneg (sq_nonneg _) hℓ₀.le
  let A₀ := 1+A^2+dimPenalty d
  have hA : 1≤A₀ := by dsimp [A₀]; linarith only [sq_nonneg A,hk]
  have hTL : T≤L := (le_mul_of_one_le_right (by linarith : 0≤T) hA).trans hL
  have hL₁ : 1≤L := hS.trans (hV.trans (hT.trans hTL))
  have hD : T*dimPenalty d≤L := (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg A] : dimPenalty d≤1+A^2+dimPenalty d) (by linarith)).trans hL
  have hW : V*(sqrt d*refineLog d) ≤ refineSpacing L d := by
    apply (le_div_iff₀ (show 0<20*(d:ℝ)+1 by positivity)).mpr
    have h₁ := mul_le_mul_of_nonneg_left (show 20*(d:ℝ)+1≤21*d by linarith)
        (show 0≤V*(sqrt d*refineLog d) by positivity [zero_le_one.trans (hS.trans hV)])
    have h₂ : 21*V*(sqrt d*refineLog d)*d ≤ T*dimPenalty d := by
      change _≤T*((d:ℝ)^2/refineLog d)
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hℓ₀).mpr
      have h₃ := mul_le_mul_of_nonneg_left (refine_log_square hd)
        (show 0≤21*V*sqrt d*d by positivity [zero_le_one.trans (hS.trans hV)])
      have he := congrArg (fun t : ℝ ↦ 336*V*d*t) (sq_sqrt hd₀.le)
      dsimp only [T]; nlinarith only [h₃,he,mul_nonneg (zero_le_one.trans (hS.trans hV)) (sq_nonneg (d:ℝ))]
    linarith only [h₁,h₂,hD]
  refine ⟨(mul_le_mul_of_nonneg_right (hV.trans hT) (zero_le_one.trans hA)).trans hL,hL₁,
    (mul_le_mul_of_nonneg_right hV (by positivity : 0≤sqrt d*refineLog d)).trans hW,?_⟩
  by_cases hh : 1000*S*d≤sqrt L
  · have hl₁ := log_le_rpow_div (by linarith only [hL₁] : 0≤1+L) (by norm_num : (0:ℝ)<1/2)
    rw [←sqrt_eq_rpow] at hl₁
    have hl₂ := (sqrt_le_iff).mpr (show 0≤2*sqrt L ∧ 1+L≤(2*sqrt L)^2 from
      ⟨by positivity,by nlinarith only [hL₁,sq_sqrt (zero_le_one.trans hL₁)]⟩)
    have hroot : 1≤sqrt L := one_le_sqrt.mpr hL₁
    have hlog : 1+log (1+L)≤5*sqrt L := by linarith only [hl₁,hl₂,hroot]
    apply (le_div_iff₀ (show 0<20*(d:ℝ)+1 by positivity)).mpr
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hS))
      (show 0≤20*(d:ℝ)+1 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hh (sqrt_nonneg L)
    have h₃ := mul_le_mul_of_nonneg_left hd₁ (show 0≤S*sqrt L by positivity [zero_le_one.trans hS])
    nlinarith only [h₁,h₂,h₃,sq_sqrt (zero_le_one.trans hL₁),mul_nonneg (by positivity : 0≤S*sqrt L) hd₀.le]
  · have hsmall : L≤B*(d:ℝ)^2 := by
      have h := pow_le_pow_left₀ (sqrt_nonneg L) (le_of_not_ge hh) 2
      rw [sq_sqrt (zero_le_one.trans hL₁),mul_pow] at h; exact h
    have hBD : 1≤B*(d:ℝ)^2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hd₁)
    have hlog := log_le_log (by positivity : 0<1+L) (by linarith : 1+L≤(2*B)*(d:ℝ)^2)
    rw [log_mul (by positivity [zero_lt_one.trans_le hB] : 2*B≠0) (by positivity),log_pow] at hlog
    norm_num1 at hlog
    have hℓ' : log d≤refineLog d := by simp [refineLog,log_mul (exp_pos _).ne' hd₀.ne']
    have hh' : 1+log (1+L)≤(2*B+6)*refineLog d := by
      nlinarith only [hlog,hℓ',hℓ,log_le_sub_one_of_pos (by positivity [zero_lt_one.trans_le hB] : 0<2*B),
        mul_le_mul_of_nonneg_left hℓ (show 0≤2*B by linarith)]
    have h₁ := mul_le_mul_of_nonneg_left hh' (zero_le_one.trans hS)
    have h₂ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hℓ₀.le hdS) (zero_le_one.trans (hS.trans hV))
    dsimp only [V] at h₂; exact (by linarith only [h₁,h₂] : S*(1+log (1+L))≤V*(sqrt d*refineLog d)).trans hW

end LastIterate.Refinement
