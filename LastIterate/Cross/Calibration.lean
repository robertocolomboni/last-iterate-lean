module

public import LastIterate.Cross.Dates

/-! The PAC level multiplier is chosen only after every numerical
comparison constant. The same multiplier works for all A, d, and
confidences simultaneously. No horizon enters these scale bounds. -/

public section
namespace LastIterate.Cross
open Real

@[expose] noncomputable def pacLevel (C₀ A d s : ℝ) : ℝ := C₀*(A^2+d^2+d*sqrt d*s)
@[expose] noncomputable def spacing (L d : ℝ) : ℝ := L/(6*d+1)

/-- Any prescribed constant can be paid for by the SAME level multiplier
in the dimensional/accuracy cost, the logarithmic lag travel and the
terminal A² cost. The numerical choice here need not be optimal. -/
theorem level_multiplier {K : ℝ} (hK : 1≤K) :
    ∃ C₀ : ℝ, 0<C₀ ∧ ∀ (A d s : ℝ), 1≤d → 1≤s →
      let L := pacLevel C₀ A d s
      let h := spacing L d
      1≤L ∧ K*(d+sqrt d*s)≤h ∧ K*(1+log (1+L))≤h ∧ K*(1+A^2)≤L := by
  let T := 100*K
  refine ⟨T^2,by dsimp [T];positivity [zero_lt_one.trans_le hK],?_⟩
  intro A d s hd hs L h
  let R := A^2+d^2+d*sqrt d*s
  have hK' : 0<K := zero_lt_one.trans_le hK
  have hd' : 0<d := zero_lt_one.trans_le hd
  have hs' : 0<s := zero_lt_one.trans_le hs
  have hT : 1≤T := by dsimp [T];linarith only [hK]
  have hR₁ : 1≤R := by dsimp [R];nlinarith only [sq_nonneg A,one_le_pow₀ hd (n := 2),mul_nonneg (mul_nonneg hd'.le (sqrt_nonneg d)) hs'.le]
  have hL : 1≤L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT) hR₁
  have hR : d^2≤R := by dsimp [R];linarith only [sq_nonneg A,mul_nonneg (mul_nonneg hd'.le (sqrt_nonneg d)) hs'.le]
  have hTsq : T≤T^2 := by nlinarith only [mul_nonneg (zero_le_one.trans hT) (sub_nonneg.mpr hT)]
  have hwidth : T^2*(d+sqrt d*s)≤7*h := by
    apply le_of_mul_le_mul_right (a := d) _ hd'
    have h1 : T^2*(d*(d+sqrt d*s))≤L := by
      change _≤T^2*R
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      dsimp [R];nlinarith only [sq_nonneg A]
    have he : h*(6*d+1)=L := div_mul_cancel₀ _ (by positivity : 6*d+1≠0)
    have hh : 0≤h := div_nonneg (zero_le_one.trans hL) (by positivity)
    nlinarith only [h1,he,mul_nonneg hh (sub_nonneg.mpr hd)]
  have hsqrt : T*d≤sqrt L := by
    apply (le_sqrt (mul_nonneg (zero_le_one.trans hT) hd'.le) (zero_le_one.trans hL)).mpr
    change _≤T^2*R
    nlinarith only [mul_le_mul_of_nonneg_left hR (sq_nonneg T)]
  have hlog : 1+log (1+L)≤5*sqrt L := by
    have h₁ := log_le_rpow_div (show 0≤1+L by linarith) (by norm_num : (0:ℝ)<1/2)
    rw [← sqrt_eq_rpow] at h₁
    have h₂ : sqrt (1+L)≤2*sqrt L := (sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [sq_sqrt (zero_le_one.trans hL),hL]⟩
    have h₃ : 1≤sqrt L := by simpa using sqrt_le_sqrt hL
    linarith only [h₁,h₂,h₃]
  refine ⟨hL,?_,?_,?_⟩
  · have ht : 7*K≤T^2 := (by dsimp [T];linarith only [hK] : 7*K≤T).trans hTsq
    linarith only [hwidth,mul_le_mul_of_nonneg_right ht (show 0≤d+sqrt d*s by positivity)]
  · apply (le_div_iff₀ (show 0<6*d+1 by positivity)).mpr
    have hden : 6*d+1≤7*d := by linarith
    have ha := mul_le_mul_of_nonneg_left hlog hK'.le
    have hb := mul_le_mul_of_nonneg_right ha (show 0≤6*d+1 by positivity)
    have hc := mul_le_mul_of_nonneg_left hden (show 0≤K*(5*sqrt L) by positivity)
    have hds : 35*K*d≤sqrt L := (mul_le_mul_of_nonneg_right (by dsimp [T];linarith only [hK] : 35*K≤T) hd'.le).trans hsqrt
    nlinarith only [hb,hc,mul_le_mul_of_nonneg_right hds (sqrt_nonneg L),sq_sqrt (zero_le_one.trans hL)]
  · have hR' : 1+A^2≤R := by dsimp [R];linarith only [one_le_pow₀ hd (n := 2),mul_nonneg (mul_nonneg hd'.le (sqrt_nonneg d)) hs'.le]
    exact mul_le_mul ((by dsimp [T];linarith only [hK] : K≤T).trans hTsq) hR' (by positivity) (sq_nonneg _)

/-- Room for variation, angular accuracy and the probabilistic slope
threshold, all with the same levels. C is an arbitrary already fixed
numerical constant representing the earlier comparison inequalities. -/
theorem comparison_calibration {C : ℝ} (hC : 1≤C) :
    ∃ C₀ : ℝ, 0<C₀ ∧ ∀ (A d s : ℝ), 1≤d → 1≤s →
      let L := pacLevel C₀ A d s
      let h := spacing L d
      let u := C*s
      let z := h/(1000*C*sqrt u)
      1≤L ∧ 0<h ∧ z≤L ∧ C*(1+sqrt d)≤z ∧ C*(d+s)≤z^2 ∧
      8*C*(1+d+s+log (1+L)+u+sqrt u*z)≤h ∧
      16*(C*sqrt u)^2/h≤1/(8*sqrt d) ∧ C*(1+A^2)≤L := by
  let K := 1000000*C^4
  have hCp : 0<C := zero_lt_one.trans_le hC
  have hpow : 1≤C^4 := one_le_pow₀ hC
  have h₃ : C^3≤C^4 := pow_le_pow_right₀ hC (by decide)
  have h₂ : C^2≤C^4 := pow_le_pow_right₀ hC (by decide)
  have h₁ : C≤C^4 := le_self_pow₀ hC (by decide)
  have hK₁ : 1≤K := by dsimp [K];linarith only [hpow]
  obtain ⟨C₀,hC₀,hscale⟩ := level_multiplier hK₁
  refine ⟨C₀,hC₀,?_⟩
  intro A d s hd hs L h u z
  obtain ⟨hL,hwidth,hlog,hbase⟩ := hscale A d s hd hs
  change K*(d+sqrt d*s)≤h at hwidth
  change K*(1+log (1+L))≤h at hlog
  change K*(1+A^2)≤L at hbase
  have hd' : 0<d := zero_lt_one.trans_le hd
  have hs' : 0<s := zero_lt_one.trans_le hs
  have hu : 1≤u := one_le_mul_of_one_le_of_one_le hC hs
  have hrt : 1≤sqrt d := by simpa using sqrt_le_sqrt hd
  have hst : 1≤sqrt s := by simpa using sqrt_le_sqrt hs
  have hut : 1≤sqrt u := by simpa using sqrt_le_sqrt hu
  have hden : 0<1000*C*sqrt u := by positivity [zero_lt_one.trans_le hut]
  have hh : 0<h := (mul_pos (zero_lt_one.trans_le hK₁) (by positivity : 0<d+sqrt d*s)).trans_le hwidth
  have hK : C≤K := by dsimp [K];linarith only [h₁,hpow]
  have hrts : s≤sqrt d*s := le_mul_of_one_le_left hs'.le hrt
  have hS : K*(sqrt d*s)≤h := (mul_le_mul_of_nonneg_left (by linarith only [hd'.le]) (zero_le_one.trans hK₁)).trans hwidth
  have hsquare : 4000*C^3≤K := by dsimp [K];linarith only [h₃,hpow]
  have hsu : sqrt u≤C*sqrt s := by
    have h := le_self_pow₀ hC (by decide : (2:ℕ)≠0)
    apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
    dsimp [u]
    nlinarith only [mul_le_mul_of_nonneg_right h hs'.le,congrArg (C^2*·) (sq_sqrt hs'.le)]
  have hzbig : 4*C*sqrt d*sqrt s≤z := by
    apply (le_div_iff₀ hden).mpr
    have hc := mul_le_mul_of_nonneg_left hsu (show 0≤4000*C^2*sqrt d*sqrt s by positivity)
    have hdamp := mul_le_mul_of_nonneg_right hsquare (show 0≤sqrt d*s by positivity)
    have he := congrArg ((4000*C^3*sqrt d)*·) (sq_sqrt hs'.le)
    nlinarith only [hc,he,hdamp,hS]
  have hzh : z≤h := div_le_self hh.le (one_le_mul_of_one_le_of_one_le (by linarith : 1≤1000*C) hut)
  have hhL : h≤L := div_le_self (zero_le_one.trans hL) (by linarith : 1≤6*d+1)
  refine ⟨hL,hh,hzh.trans hhL,?_,?_,?_,?_,?_⟩
  · have ha := le_mul_of_one_le_right (show 0≤4*C*sqrt d by positivity) hst
    nlinarith only [hzbig,ha,le_mul_of_one_le_right hCp.le hrt,hCp.le]
  · have hbig := pow_le_pow_left₀ (show 0≤4*C*sqrt d*sqrt s by positivity) hzbig 2
    have he : (4*C*sqrt d*sqrt s)^2=16*C^2*d*s := by
      simp only [mul_pow,sq_sqrt hd'.le,sq_sqrt hs'.le];ring
    rw [he] at hbig
    have hdS := le_mul_of_one_le_right hd'.le hs
    have hsD := le_mul_of_one_le_left hs'.le hd
    have hpos := mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by decide : (2:ℕ)≠0)) (mul_nonneg hd'.le hs'.le)
    nlinarith only [hbig,hpos,mul_le_mul_of_nonneg_left hdS hCp.le,mul_le_mul_of_nonneg_left hsD hCp.le,
      mul_nonneg (sq_nonneg C) (mul_nonneg hd'.le hs'.le)]
  · have hh₁ := mul_le_mul_of_nonneg_right (show 64*C^2≤K by dsimp [K];linarith only [h₂,hpow])
      (show 0≤d+sqrt d*s by positivity)
    have hh₂ := mul_le_mul_of_nonneg_right (show 64*C≤K by dsimp [K];linarith only [h₁,hpow])
      (show 0≤1+log (1+L) by linarith only [log_nonneg (by linarith : 1≤1+L)])
    have hvar : 1000*C*sqrt u*z=h := by dsimp only [z];field_simp
    have hd₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by decide : (2:ℕ)≠0)) (show 0≤d+sqrt d*s by positivity)
    dsimp only [u] at hvar ⊢
    nlinarith only [hwidth,hlog,hh₁,hh₂,hvar,hd₁,mul_le_mul_of_nonneg_left hrts hCp.le,
      mul_le_mul_of_nonneg_left hrts (sq_nonneg C),mul_nonneg (sq_nonneg C) hd'.le,hh.le]
  · apply (div_le_div_iff₀ hh (by positivity : 0<8*sqrt d)).mpr
    have hn := mul_le_mul_of_nonneg_right (show 128*C^3≤K by dsimp [K];linarith only [h₃,hpow])
      (show 0≤sqrt d*s by positivity)
    have he := congrArg ((128*C^2*sqrt d)*·) (sq_sqrt (zero_le_one.trans hu))
    dsimp only [u] at he ⊢
    nlinarith only [hn,hS,he]
  · exact (mul_le_mul_of_nonneg_right hK (by positivity)).trans hbase

end LastIterate.Cross
