module
public import LastIterate.Cross.NumericalConfig
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! All confidence budgets at the prescribed s0 and ceiling row count.
Constants are selected before the horizon, dimension, and confidence. -/
@[expose] public section
namespace LastIterate.Cross
open Real

noncomputable def confidenceLog (d δ : ℝ) := log (100*exp 1*d/δ)
noncomputable def rowCoefficient (c C : ℝ) := max (10*(C+1)) ((C+1)/c)
noncomputable def rowCount (T d s : ℝ) := ⌈T*(d+s)⌉₊

theorem confidence_log_facts {d δ : ℝ} (hd : 1≤d) (hp : 0<δ) (hδ : δ<1) :
    let s := confidenceLog d δ
    1≤s ∧ d≤exp s ∧ exp (-s)≤δ/(100*d) ∧ s≤101*log (exp 1*d/δ) := by
  intro s
  have hd' := zero_lt_one.trans_le hd
  have he : 1≤exp 1 := one_le_exp (by norm_num)
  have hq : exp 1≤exp 1*d/δ := (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (hδ.le.trans hd) (exp_nonneg 1))
  have hlog : 1≤log (exp 1*d/δ) := (log_exp 1).symm.le.trans (log_le_log (exp_pos _) hq)
  have hl : s=log 100+log (exp 1*d/δ) := by
    dsimp [s,confidenceLog]; rw [← log_mul (by norm_num : (100:ℝ)≠0) (by positivity)]; congr 1; ring
  have hx : exp s=100*exp 1*d/δ := exp_log (by positivity)
  refine ⟨by rw [hl];linarith only [log_nonneg (by norm_num : (1:ℝ)≤100),hlog],?_,?_,?_⟩
  · rw [hx]; apply (le_div_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left he hd'.le,mul_le_mul_of_nonneg_left hδ.le hd'.le,hd'.le]
  · rw [exp_neg,hx,inv_div]; exact div_le_div_of_nonneg_left hp.le (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left he hd'.le])
  · rw [hl]; nlinarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100),hlog]

theorem row_coefficient_facts {c C : ℝ} (hc : 0<c) (hC : 0≤C) :
    1≤rowCoefficient c C ∧ 10*C≤rowCoefficient c C ∧ C+1≤c*rowCoefficient c C := by
  have h := le_max_left (10*(C+1)) ((C+1)/c)
  have h' := (div_le_iff₀ hc).mp (le_max_right (10*(C+1)) ((C+1)/c))
  dsimp [rowCoefficient]; exact ⟨by linarith,by linarith,by linarith only [h']⟩

theorem numerical_prob {c C T M d s δ L z : ℝ} (hc : 0<c) (hC : 0≤C)
    (hd : 1≤d) (hs : 1≤s) (he : d≤exp s) (hδe : exp (-s)≤δ/(100*d))
    (hT : 1≤T) (hcT : C+1≤c*T) (hM : 2+C*(2*T+2)≤M)
    (hLL : 10^12*s≤L) (hzz : 10^13*s≤z^2) :
    let R := rowCount T d s
    let u := M*s
    let ε := C*((R:ℝ)+1)*exp (-u)+C*exp (-c*(R:ℝ))+exp (-u)+exp (-u)
    exp (-u)+(exp (-L/10^12)+(6*d)*(4*exp (-(z^2/10^13))))+(6*d)*ε≤δ := by
  intro R u ε
  have hs0 := zero_lt_one.trans_le hs
  have hT0 := zero_lt_one.trans_le hT
  have hd0 := zero_lt_one.trans_le hd
  have hr : T*(d+s)≤R := Nat.le_ceil _
  have hr' : (R:ℝ)<T*(d+s)+1 := Nat.ceil_lt_add_one (by positivity)
  have hcs : C≤(C+1)*s-s := by nlinarith only [mul_le_mul_of_nonneg_left hs hC]
  have hcR : C+s ≤ c*R := by
    have hcost := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (show s≤d+s by linarith) hT0.le).trans hr) hc.le
    nlinarith only [hcs,hcost,mul_le_mul_of_nonneg_right hcT hs0.le]
  have heS : 1≤exp s := one_le_exp hs0.le
  have hsE : s≤exp s := by linarith only [add_one_le_exp s]
  have hbR : (R:ℝ)+1≤(2*T+2)*exp s := by
    nlinarith only [hr'.le,heS,mul_le_mul_of_nonneg_left he hT0.le,mul_le_mul_of_nonneg_left hsE hT0.le]
  let U := C*(2*T+2)
  have hU : 0≤U := by dsimp [U]; positivity
  have hUe : U≤exp U := by linarith only [add_one_le_exp U]
  have hu : U+2*s≤u := by
    change U+2*s≤M*s
    nlinarith only [mul_le_mul_of_nonneg_right (show 2+U≤M from hM) hs0.le,mul_le_mul_of_nonneg_left hs hU]
  have pay (a b : ℝ) (hab : a≤exp b) (k : ℝ) (hk : b+s≤k) : a*exp (-k)≤exp (-s) := by
    refine (mul_le_mul_of_nonneg_right hab (exp_nonneg _)).trans ?_
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have h1 : C*((R:ℝ)+1)*exp (-u)≤exp (-s) := by
    apply pay _ (U+s) _ u (by linarith only [hu])
    rw [exp_add]; exact (mul_le_mul_of_nonneg_left hbR hC).trans (by
      grw [← hUe]; dsimp [U]; ring_nf; rfl)
  have h2 : C*exp (-c*(R:ℝ))≤exp (-s) := by
    rw [neg_mul]; exact pay _ C (by linarith only [add_one_le_exp C]) _ hcR
  have h3 : exp (-u)≤exp (-s) := exp_le_exp.mpr (by linarith only [hu,hU,hs])
  have h4 : exp (-L/10^12)≤exp (-s) := exp_le_exp.mpr (by linarith only [hLL])
  have h5 : exp (-(z^2/10^13))≤exp (-s) := exp_le_exp.mpr (by linarith only [hzz])
  have hε : ε≤4*exp (-s) := by dsimp [ε];linarith only [h1,h2,h3]
  have htot : (2+48*d)*exp (-s)≤δ := by
    have h := (le_div_iff₀ (show 0<100*d by positivity)).mp hδe
    nlinarith only [h,mul_le_mul_of_nonneg_right hd (exp_nonneg (-s)),exp_nonneg (-s)]
  nlinarith only [htot,h3,h4,mul_le_mul_of_nonneg_left h5 hd0.le,mul_le_mul_of_nonneg_left hε hd0.le]

end LastIterate.Cross
