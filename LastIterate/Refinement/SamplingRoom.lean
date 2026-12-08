module
public import LastIterate.Refinement.CalibrationConfig

/-! Selection of the logarithmic moment and number of rows in the refined
proof. Pay the union over the dyadic mesh and all per-comparison exceptions
before multiplying by the number of comparisons. -/
@[expose] public section
namespace LastIterate.Refinement
open Real Cross
theorem refine_log {d : ℕ} (hd : 0<d) :
    1≤refineLog d ∧ refineLog d≤d ∧ exp (refineLog d)=exp 1*d := by
  have hp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have h₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have he : refineLog d=1+log d := by dsimp [refineLog]; rw [log_mul (exp_pos _).ne' hp.ne',log_exp]
  exact ⟨by rw [he]; linarith only [log_nonneg h₁],by rw [he]; linarith only [log_le_sub_one_of_pos hp],
    exp_log (by positivity)⟩

theorem logarithmic_payment {H : ℝ} (hH : 1≤H) :
    ∃ U : ℝ,2≤U ∧ ∀ {d : ℕ},0<d →
      (H*(1+U)*d)*exp (-(U*refineLog d)) ≤ 1/(100000*(20*(d:ℝ)+1)) := by
  let U := 1000000000*H
  have hU : 4≤U := by dsimp [U];linarith
  refine ⟨U,by linarith,?_⟩; intro d hd
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hℓ,_,he⟩ := refine_log hd
  have hsplit : (U-2)+2*refineLog d≤U*refineLog d := by
    nlinarith only [mul_nonneg (show 0≤U-2 by linarith) (sub_nonneg.mpr hℓ)]
  have hx : (U/4)^2≤exp (U-2) := by
    have h := add_one_le_exp (U/4)
    have he₁ := pow_le_pow_left₀ (show 0≤U/4 by linarith) (show U/4≤exp (U/4) by linarith) 2
    rw [sq (exp _),← exp_add] at he₁
    exact he₁.trans (exp_le_exp.mpr (by linarith))
  have hbig : 2100000*H*(1+U)≤exp (U-2) := by
    apply le_trans _ hx
    dsimp [U]; nlinarith only [mul_nonneg (by linarith : 0≤H) (sub_nonneg.mpr hH)]
  have hdexp : (d:ℝ)^2≤exp (2*refineLog d) := by
    rw [two_mul,exp_add,he]
    exact_mod_cast (show (d:ℝ)^2≤(exp 1*d)*(exp 1*d) by
      rw [←sq]; exact pow_le_pow_left₀ hd₀.le (le_mul_of_one_le_left hd₀.le (one_le_exp (by norm_num))) 2)
  have hpay := mul_le_mul hbig hdexp (sq_nonneg _) (exp_nonneg _)
  rw [← exp_add] at hpay
  have h := hpay.trans (exp_le_exp.mpr hsplit)
  rw [exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (exp_pos _) (show 0<100000*(20*(d:ℝ)+1) by positivity)).mpr
  have hd' := mul_le_mul_of_nonneg_left (show 20*(d:ℝ)+1≤21*d by linarith) (show 0≤100000*H*(1+U)*d by positivity [zero_le_one.trans hH,show 0≤U by linarith])
  nlinarith only [hd',h]

theorem sampling_room {Q : ℕ} (hQ : 0<Q) {c C : ℝ} (hc : 0<c) (hC : 1≤C) :
    ∃ U R B : ℝ, SamplingRoom Q c C U R B := by
  let R := max (24*C) (1/c)
  have hR₀ : 24*C≤R := le_max_left .. 
  have hR : 1≤R := by linarith
  have hcR : 1≤c*R := by have h := (div_le_iff₀ hc).mp (show 1/c≤R from le_max_right ..); linarith
  let J := travelBase R Q
  have hQ₁ : (1:ℝ)≤Q := Nat.one_le_cast.mpr hQ
  have hJ : 0≤J := by dsimp [J,travelBase]; positivity [log_nonneg hQ₁,show 0≤R+2 by linarith]
  have hlog₂ : 0<log 2 := log_pos (by norm_num)
  let H := C*(R+2)+C+3+2*(J/log 2)
  have hH : 1≤H := by dsimp [H]; nlinarith only [hC,mul_nonneg (zero_le_one.trans hC) (show 0≤R+2 by linarith),div_nonneg hJ hlog₂.le]
  obtain ⟨U,hU,hpayment⟩ := logarithmic_payment hH
  let B := (R+2+2*J)*(1+U)
  refine ⟨U,R,B,⟨hU,hR,?_⟩⟩; intro d hd u r
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hℓ,hlD,_⟩ := refine_log hd
  have hU₀ : 0≤U := by linarith
  have hu : 2≤u := by change _≤U*refineLog d; linarith only [le_mul_of_one_le_right hU₀ hℓ,hU]
  have hud : u≤U*d := mul_le_mul_of_nonneg_left hlD hU₀
  have hr : R*(d+u)≤(r:ℝ) := Nat.le_ceil _
  have hr' : (r:ℝ)<R*(d+u)+1 := Nat.ceil_lt_add_one (by positivity [show 0≤R by linarith,show 0≤u by linarith])
  have hr₁ : 0<r := by
    exact Nat.cast_pos.mp ((mul_pos (by linarith : 0<R) (by linarith : 0<(d:ℝ)+u)).trans_le hr)
  let W := (1+U)*d
  have hWd : (d:ℝ)≤W := by dsimp [W]; nlinarith only [mul_nonneg hU₀ hd₀.le]
  have hW : 1≤W := hd₁.trans hWd
  have hdu : (d:ℝ)+u≤W := by dsimp [W]; linarith
  have hrW : (r:ℝ)+1≤(R+2)*W := by nlinarith only [hr'.le,mul_le_mul_of_nonneg_left hdu (show 0≤R by linarith),hW]
  have hJr : log (span Q r)≤J*(2*W) := by
    have hs := (travel_base_bound hQ hR hd₁ (show 1≤u by linarith) hr'.le).2
    exact hs.trans (mul_le_mul_of_nonneg_left (by linarith) hJ)
  have hcr : u≤c*r := by nlinarith only [mul_le_mul_of_nonneg_left hr hc.le,
    mul_le_mul_of_nonneg_right hcR (show 0≤(d:ℝ)+u by linarith),hd₀.le]
  have hJ' := (div_le_div_of_nonneg_right hJr hlog₂.le)
  have he : exp (-c*r)≤exp (-u) := exp_le_exp.mpr (by linarith)
  have htot : C*(r+1)+C+3+log (span Q r)/log 2≤ H*W := by
    dsimp only [H]; rw [mul_div_right_comm] at hJ'
    nlinarith only [mul_le_mul_of_nonneg_left hrW (zero_le_one.trans hC),
      mul_le_mul_of_nonneg_left hW (show 0≤C+3 by linarith),hJ']
  refine ⟨hu,hr₁,?_,?_,?_,?_⟩
  · nlinarith only [hr,mul_le_mul_of_nonneg_right hR₀ hd₀.le,
      mul_le_mul_of_nonneg_left hd₁ (zero_le_one.trans hC),mul_nonneg (show 0≤R by linarith) (show 0≤u by linarith)]
  · change _ ≤ (R+2+2*J)*(1+U)*d
    rw [mul_assoc]; change _ ≤ (R+2+2*J)*W
    nlinarith only [hrW,mul_nonneg hJ (zero_le_one.trans hW)]
  · change _ ≤ (R+2+2*J)*(1+U)*d
    rw [mul_assoc]; change _ ≤ (R+2+2*J)*W
    nlinarith only [hJr,mul_nonneg (show 0≤R+2 by linarith) (zero_le_one.trans hW)]
  · refine le_trans ?_ (hpayment hd)
    change _ ≤ H*(1+U)*d*exp (-u)
    rw [mul_assoc H (1+U)]; change refineFailure Q r u c C≤H*W*exp (-u)
    dsimp [refineFailure]
    linarith only [mul_le_mul_of_nonneg_left he (zero_le_one.trans hC),mul_le_mul_of_nonneg_right htot (exp_nonneg (-u))]

end LastIterate.Refinement
