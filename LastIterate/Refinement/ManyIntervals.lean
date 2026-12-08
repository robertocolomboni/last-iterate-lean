module
public import LastIterate.Refinement.Calibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Real

theorem many_calibration_real {d N K : ℝ} (hd : 2≤d) (hN : 0≤N) (hK : 1≤K)
    (hsize : N ≤ K*(d+d^2/log (gridRatio d))) :
    let r : ℝ := gridRatio d
    d*log (2*r)+N+r^2*sqrt (N*d*log (1+N/d)) ≤ 5000*K*(d^2/log (exp 1*d)) := by
  let r : ℝ := gridRatio d
  let z := root8 d
  let L := log (exp 1+d)
  let g := d^2/L
  obtain ⟨hL,hrh,hrL,hLr,hLsq,hLd⟩ := calibration_logs hd
  change 1≤L at hL; change 1/2≤log r at hrh; change log r≤L at hrL; change L≤24*log r at hLr
  change L^2≤576*z^4 at hLsq; change L≤d at hLd; change N≤K*(d+d^2/log r) at hsize
  obtain ⟨hz,hr,_,hrz⟩ := ratio_limits hd
  change 2≤r at hr; change 1≤z at hz; change r≤2*z at hrz
  have hd' : 0<d := by linarith
  have hK' : 0<K := by linarith
  have hLp : 0<L := by linarith
  have hrp : 0<log r := by linarith
  have hg : g*L=d^2 := div_mul_cancel₀ _ hLp.ne'
  have hg0 : 0≤g := by dsimp [g]; positivity
  have hdg : d≤g := by apply (le_of_mul_le_mul_right (a:=L) _ hLp); nlinarith only [hg,mul_le_mul_of_nonneg_left hLd hd'.le]
  have hg24 : d^2/log r ≤ 24*g := (div_le_iff₀ hrp).mpr (by nlinarith only [hg,mul_le_mul_of_nonneg_left hLr hg0])
  have hn25 : N≤25*K*g := hsize.trans (by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hdg hg24) hK'.le])
  have hn2 : d^2/log r ≤ 2*d^2 := (div_le_iff₀ hrp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hrh (sq_nonneg d)])
  have hm1 : 1+N/d ≤ (3*K)*(exp 1+d) := by
    rw [show 1+N/d=(d+N)/d by field_simp,div_le_iff₀ hd']
    have hdd := mul_le_mul_of_nonneg_left hK hd'.le
    have hkd : 0≤K*d := mul_nonneg hK'.le hd'.le
    nlinarith only [hsize,mul_le_mul_of_nonneg_left hn2 hK'.le,hdd,
      mul_le_mul_of_nonneg_left exp_one_gt_two.le hkd,mul_nonneg hK'.le (sq_nonneg d),hkd]
  have hlg : log (1+N/d) ≤ 4*K*L := by
    have hm := log_le_log (by positivity) hm1
    rw [log_mul (by positivity) (by positivity)] at hm
    change log (1+N/d)≤log (3*K)+L at hm
    nlinarith only [hm,log_le_sub_one_of_pos (by positivity : 0<3*K),mul_le_mul_of_nonneg_left hL hK'.le,mul_le_mul_of_nonneg_right hK hLp.le]
  have hz8 : z^8=d := root8_pow hd'.le
  have hz4 : z^4≤z^8 := pow_le_pow_right₀ hz (by norm_num)
  have hp4 := pow_le_pow_left₀ (by linarith : 0≤r) hrz 4
  have hu : r^4*L^2 ≤ 9216*d := by
    have hh := mul_le_mul hp4 hLsq (sq_nonneg _) (by positivity)
    nlinarith only [hh,hz8]
  have hkey : r^4*d*L ≤ 9216*g := by
    apply (le_of_mul_le_mul_right (a:=L) _ hLp)
    nlinarith only [mul_le_mul_of_nonneg_left hu hd'.le,hg]
  have he : r^4*d*log (1+N/d)≤36864*K*g := by
    nlinarith only [mul_le_mul_of_nonneg_left hlg (show 0≤r^4*d by positivity),
      mul_le_mul_of_nonneg_left hkey hK'.le]
  have hlog : 0≤log (1+N/d) := log_nonneg (by linarith [div_nonneg hN hd'.le])
  have hmat : r^2*sqrt (N*d*log (1+N/d))≤960*K*g := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hh := mul_le_mul he hn25 hN (show 0≤36864*K*g by positivity)
    nlinarith only [hh,congrArg (r^4*·) (sq_sqrt (mul_nonneg (mul_nonneg hN hd'.le) hlog))]
  have hlentry : d*log (2*r) ≤ 1152*g := by
    have hlog2r : log (2*r)≤2*L := by rw [log_mul (by norm_num) (by linarith)]; linarith [log_le_log (by norm_num : (0:ℝ)<2) hr]
    have hLL : L^2 ≤ 576*d := by linarith only [hz4,hz8,hLsq]
    have hdLg : d*L ≤ 576*g := by
      apply (le_of_mul_le_mul_right (a:=L) _ hLp)
      nlinarith only [mul_le_mul_of_nonneg_left hLL hd'.le,hg]
    nlinarith only [mul_le_mul_of_nonneg_left hlog2r hd'.le,hdLg]
  have hD : log (exp 1*d)=1+log d := by rw [log_mul (exp_ne_zero _) hd'.ne',log_exp]
  have hDpos : 0<log (exp 1*d) := by rw [hD]; linarith [log_nonneg (by linarith : 1≤d)]
  have hD2 : log (exp 1*d)≤2*L := by rw [hD]; linarith [show log d ≤ L from log_le_log hd' (by linarith [exp_pos 1])]
  have hgD : g ≤ 2*(d^2/log (exp 1*d)) := by
    rw [← mul_div_assoc,le_div_iff₀ hDpos]
    nlinarith only [hg,mul_le_mul_of_nonneg_left hD2 hg0]
  change d*log (2*r)+N+r^2*sqrt (N*d*log (1+N/d)) ≤ _
  nlinarith only [hmat,hn25,hlentry,mul_le_mul_of_nonneg_right hK hg0,
    mul_le_mul_of_nonneg_left hgD hK'.le,mul_nonneg hK'.le hg0]

theorem many_calibration {d : ℕ} (hd : 0<d) {N K : ℝ} (hN : 0≤N) (hK : 1≤K)
    (hsize : N ≤ K*(d+(d:ℝ)^2/log (gridRatio d))) :
    let r : ℝ := gridRatio d
    d*log (2*r)+N+r^2*sqrt (N*d*log (1+N/d)) ≤ 5000*K*((d:ℝ)^2/log (exp 1*d)) := by
  by_cases hd1 : d=1
  · subst d
    have hr : gridRatio 1=2 := by norm_num [gridRatio,root8]
    norm_num [hr] at hsize ⊢
    have hh := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2); norm_num at hh
    have hn : N≤3*K := hsize.trans (by nlinarith [mul_le_mul_of_nonneg_left (show (log 2)⁻¹ ≤ 2 by
      rw [inv_eq_one_div,div_le_iff₀ (log_pos (by norm_num))]; linarith) (by linarith : 0≤K)])
    have hl : log (1+N)≤N := by linarith [log_le_sub_one_of_pos (by linarith : 0<1+N)]
    have hs : sqrt (N*log (1+N))≤N := by
      apply (sq_le_sq₀ (sqrt_nonneg _) hN).mp
      rw [sq_sqrt (mul_nonneg hN (log_nonneg (by linarith)))]
      nlinarith only [mul_le_mul_of_nonneg_left hl hN]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  · exact many_calibration_real (by exact_mod_cast (show 2≤d by omega)) hN hK hsize
end LastIterate.Refinement
