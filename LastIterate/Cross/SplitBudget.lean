module
public import LastIterate.Cross.NumericalProbability
import Mathlib.Analysis.Complex.ExponentialBounds
/-! The stronger, separately allocated budgets in the table, not only
the aggregate bound. For s = log(100 e d/delta), keep the factor e. -/
public section
namespace LastIterate.Cross
open Real
theorem confidenceLog_budget {d δ : ℝ} (hd : 0<d) (hδ : 0<δ) :
    exp (-confidenceLog d δ)≤δ/(250*d) := by
  rw [confidenceLog,exp_neg,exp_log (by positivity),inv_div]
  apply div_le_div_of_nonneg_left hδ.le (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right exp_one_gt_d9.le hd.le,hd.le]

theorem numerical_split {c C T M d s δ L z : ℝ} (hc : 0<c) (hC : 0≤C)
    (hd : 1≤d) (hs : 1≤s) (he : d≤exp s) (hδe : exp (-s)≤δ/(250*d))
    (hT : 1≤T) (hcT : C+1≤c*T) (hM : 2+C*(2*T+2)≤M)
    (hLL : 10^12*s≤L) (hzz : 10^13*s≤z^2) :
    let R := rowCount T d s
    let u := M*s
    let ε := C*((R:ℝ)+1)*exp (-u)+C*exp (-c*(R:ℝ))+exp (-u)+exp (-u)
    exp (-u)≤δ/4 ∧ exp (-L/10^12)+(6*d)*(4*exp (-(z^2/10^13)))≤δ/4 ∧ ε≤δ/(10*(6*d)) := by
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
  have hbudget := (le_div_iff₀ (show 0<250*d by positivity)).mp hδe
  have hed := mul_le_mul_of_nonneg_right hd (exp_nonneg (-s))
  refine ⟨by linarith only [h3,hbudget,hed,exp_nonneg (-s)],?_,?_⟩
  · nlinarith only [hbudget,h4,hed,mul_le_mul_of_nonneg_left h5 hd0.le,exp_nonneg (-s)]
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hbudget,mul_le_mul_of_nonneg_left hε hd0.le,mul_nonneg hd0.le (exp_nonneg (-s))]
end LastIterate.Cross

