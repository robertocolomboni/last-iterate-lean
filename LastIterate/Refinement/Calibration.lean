module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Real
@[expose] noncomputable def root8 (w : ℝ) : ℝ := w^(1/8:ℝ)
@[expose] noncomputable def gridRatio (w : ℝ) : ℕ := max 2 ⌈root8 w⌉₊
@[expose] noncomputable def profile (d t : ℝ) : ℝ := t/log (exp 1+t/d)
@[expose] noncomputable def gridCount (d t : ℝ) : ℝ := 1+t/(2*log (gridRatio (t/d)))
@[expose] noncomputable def gridCost (d R N : ℝ) : ℝ := log (2*R)+N+R^2*sqrt (N*d*log (1+N/d))

theorem root8_pow {w : ℝ} (hw : 0≤w) : (root8 w)^8=w := by
  rw [root8,← rpow_natCast,← rpow_mul hw]; norm_num

theorem ratio_limits {w : ℝ} (hw : 2≤w) :
    1≤root8 w ∧ 2≤(gridRatio w:ℝ) ∧ root8 w≤(gridRatio w:ℝ) ∧ (gridRatio w:ℝ)≤2*root8 w := by
  have hz : 1≤root8 w := one_le_rpow (by linarith) (by norm_num)
  have hc := Nat.ceil_lt_add_one (show 0≤root8 w by linarith)
  simp only [gridRatio,Nat.cast_max,Nat.cast_ofNat]
  exact ⟨hz,le_max_left _ _,(Nat.le_ceil _).trans (le_max_right _ _),max_le (by linarith) (by linarith)⟩

theorem calibration_logs {w : ℝ} (hw : 2≤w) :
    let R : ℝ := gridRatio w
    let L := log (exp 1+w)
    1≤L ∧ 1/2≤log R ∧ log R≤L ∧ L≤24*log R ∧ L^2≤576*(root8 w)^4 ∧ L≤w := by
  dsimp only
  let z := root8 w
  let r : ℝ := gridRatio w
  let L := log (exp 1+w)
  obtain ⟨hz,hr,hzr,hrz⟩ := ratio_limits hw
  change 1≤z at hz
  change 2≤r at hr
  change z≤r at hzr
  change r≤2*z at hrz
  change 1≤L ∧ 1/2≤log r ∧ log r≤L ∧ L≤24*log r ∧ L^2≤576*z^4 ∧ L≤w
  have hpow : z^8=w := root8_pow (by linarith)
  have hz2 : z≤z^2 := by nlinarith [mul_nonneg (by linarith : 0≤z-1) (by linarith : 0≤z)]
  have hz28 : z^2≤z^8 := pow_le_pow_right₀ hz (by norm_num)
  have hw3 : exp 1+w≤w^3 := by nlinarith [exp_one_lt_three,sq_nonneg (w-2),mul_nonneg (by linarith : 0≤w-2) (sq_nonneg (w-2))]
  have hl : L ≤ 3*log w := (log_le_log (by positivity) hw3).trans_eq (log_pow _ _)
  have hlz : L≤24*log z := by rw [← hpow,log_pow] at hl; norm_num at hl; linarith
  have hL1 : 1≤L := by calc
    1 = log (exp 1) := (log_exp _).symm
    _ ≤ _ := log_le_log (exp_pos _) (by linarith)
  have hrhalf : 1/2≤log r := by
    have hm := log_le_log (by norm_num : (0:ℝ)<2) hr
    have ht := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2); norm_num at ht; linarith
  have hrL : log r≤L := log_le_log (by linarith) (by nlinarith [exp_one_gt_two,sq_nonneg (z-1)])
  have hlr : L≤24*log r := hlz.trans (by gcongr)
  have hl2 : L^2≤576*z^4 := by
    have hl' : L≤24*z^2 := by linarith [log_le_sub_one_of_pos (by linarith : 0<z)]
    have hp := pow_le_pow_left₀ (by linarith : 0≤L) hl' 2
    nlinarith only [hp]
  have hwL : L≤w := by
    have hp : 0<1+w/exp 1 := by positivity
    have he : exp 1+w=exp 1*(1+w/exp 1) := by field_simp
    have ht : w/exp 1 ≤ w/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) exp_one_gt_two.le
    dsimp [L]; rw [he,log_mul (exp_ne_zero _) hp.ne',log_exp]
    linarith [log_le_sub_one_of_pos hp]
  exact ⟨hL1,hrhalf,hrL,hlr,hl2,hwL⟩

theorem grid_calibration {d t : ℝ} (hd : 1≤d) (hw : 2≤t/d) :
    let r : ℝ := gridRatio (t/d)
    let N := gridCount d t
    let g := profile d t
    g/2 ≤ N ∧ N≤1+12*g ∧ r^4*d*log (1+N/d)≤18432*N ∧
      gridCost d r N ≤ 24000*(1+g) := by
  let w := t/d
  let r : ℝ := gridRatio w
  let z := root8 w
  let L := log (exp 1+w)
  let N := gridCount d t
  let g := profile d t
  have hd' : 0<d := by linarith
  have hw' : 2≤w := hw
  have ht : t=d*w := by dsimp [w]; field_simp
  have ht' : 0<t := by rw [ht]; positivity [show 0<w by linarith]
  obtain ⟨hL,hrh,hrL,hLr,hLsq,hLw⟩ := calibration_logs hw'
  change 1≤L at hL; change 1/2≤log r at hrh; change log r≤L at hrL
  change L≤24*log r at hLr; change L^2≤576*z^4 at hLsq
  have hLp : 0<L := by linarith
  have hrp : 0<2*log r := by linarith
  have hN : N=1+t/(2*log r) := rfl
  have hg : g=t/L := rfl
  have hgt : g*L=t := by rw [hg,div_mul_cancel₀ _ hLp.ne']
  have hg0 : 0≤g := by rw [hg]; positivity
  have hNpos : 0<N := by rw [hN]; positivity
  have hrl : N*(2*log r)=2*log r+t := by rw [hN,add_mul,one_mul,div_mul_cancel₀ _ hrp.ne']
  have hNg : g/2≤N := by
    apply (le_of_mul_le_mul_right (a:=2*log r) _ hrp)
    nlinarith only [hrl,hgt,mul_le_mul_of_nonneg_left hrL hg0,hrp.le]
  have hgN : N≤1+12*g := by
    apply (le_of_mul_le_mul_right (a:=2*log r) _ hrp)
    nlinarith only [hrl,hgt,mul_le_mul_of_nonneg_left hLr hg0]
  have hrw : N≤1+t := by rw [hN]; gcongr; exact (div_le_self ht'.le (by linarith))
  have hrnd : 1+N/d≤exp 1+w := by
    rw [show 1+N/d=(d+N)/d by field_simp,div_le_iff₀ hd']; nlinarith [mul_le_mul_of_nonneg_left exp_one_gt_two.le hd'.le]
  have hgr : log (1+N/d) ≤ L := log_le_log (by positivity) hrnd
  obtain ⟨hz,hr,_,hrz⟩ := ratio_limits hw'
  change 2≤r at hr; change 1≤z at hz; change r≤2*z at hrz
  have hz8 : z^8=w := root8_pow (by linarith)
  have hp4 := pow_le_pow_left₀ (by linarith : 0≤r) hrz 4
  have hu : r^4*L^2 ≤ 9216*w := by
    have hh := mul_le_mul hp4 hLsq (sq_nonneg _) (by positivity)
    nlinarith only [hh,hz8]
  have hkey : r^4*d*L ≤ 9216*g := by
    apply (le_of_mul_le_mul_right (a:=L) _ hLp)
    nlinarith only [mul_le_mul_of_nonneg_left hu hd'.le,hgt,ht]
  have he : r^4*d*log (1+N/d)≤18432*N := by
    have hle := mul_le_mul_of_nonneg_left hgr (mul_nonneg (pow_nonneg (by linarith : 0≤r) 4) hd'.le)
    linarith only [hle,hkey,hNg]
  have hlog : 0≤log (1+N/d) := log_nonneg (by linarith [div_nonneg hNpos.le hd'.le])
  have hmat : r^2*sqrt (N*d*log (1+N/d))≤136*N := by
    have hh := mul_le_mul_of_nonneg_left he hNpos.le
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hh,sq_nonneg N,congrArg (r^4*·) (sq_sqrt (mul_nonneg (mul_nonneg hNpos.le hd'.le) hlog))]
  have hlog2r : log (2*r) ≤ 2*L := by rw [log_mul (by norm_num) (by linarith)]; linarith [log_le_log (by norm_num : (0:ℝ)<2) hr]
  have hz4 : z^4≤z^8 := pow_le_pow_right₀ hz (by norm_num)
  have hlG : L ≤ 576*g := by
    apply (le_of_mul_le_mul_right (a:=L) _ hLp)
    nlinarith only [hLsq,hz4,hz8,hgt,ht,mul_le_mul_of_nonneg_right hd (by linarith : 0≤w)]
  exact ⟨hNg,hgN,he,by change log (2*r)+N+r^2*sqrt (N*d*log (1+N/d)) ≤ _; linarith only [hlog2r,hmat,hlG,hgN,hg0]⟩
end LastIterate.Refinement
