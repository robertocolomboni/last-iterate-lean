module

public import LastIterate.Signs.Arrangements
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! # Absorption of the arrangement factor for m proportional to q+1 -/
public section
namespace LastIterate.Signs

open Filter
open scoped Topology

/-- The constants are independent of dimension and row laws. This is the
analytic step that requires (m/q)^q growth, not m^q growth. -/
theorem exists_row_sample_scale {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m q : ℕ}, C*((q:ℝ)+1) ≤ m →
      0 < m ∧ Real.exp (-(3*p*m/16)^2/(2*m)) ≤ 1/2 ∧
        (0 < q → (8/3 : ℝ)*(faceCapacity (4*M*m) q * Real.exp (-(p*m/4)^2/(2*m))) ≤
          Real.exp (-(p^2/64)*m)) := by
  let a := p^2/128
  have ha : 0 < a := by dsimp [a]; positivity
  let K := Real.exp 2 * (4*M)
  have hK : 0 < K := by dsimp [K]; positivity
  have hlog : Tendsto (fun t : ℝ ↦ (Real.log K + Real.log t)/t) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ Real.log t/t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h3 : Tendsto (fun t : ℝ ↦ Real.log K/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [add_div] using h3.add h2
  obtain ⟨C₀,hC₀⟩ := eventually_atTop.mp (hlog.eventually_lt_const ha)
  let C := max 1 (max C₀ (Real.log (8/3)/a))
  have hC : 1 ≤ C := le_max_left .. 
  have hC₀' : C₀ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hCl : Real.log (8/3)/a ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro m q hm
  have hCm : C ≤ m := (le_mul_of_one_le_right (zero_le_one.trans hC) (by linarith only [Nat.cast_nonneg (α := ℝ) q] : 1 ≤ (q:ℝ)+1)).trans hm
  have hm' : 0 < (m:ℝ) := zero_lt_one.trans_le (hC.trans hCm)
  have hma : Real.log (8/3) ≤ a*m := by
    have h := (div_le_iff₀ ha).mp (hCl.trans hCm)
    linarith only [h]
  have hExp : (8/3:ℝ) ≤ Real.exp (a*m) := (Real.log_le_iff_le_exp (by norm_num)).mp hma
  have hid1 : -(3*p*(m:ℝ)/16)^2/(2*m) = -(9*a*m/4) := by dsimp [a]; field_simp; ring
  have hid2 : -(p*(m:ℝ)/4)^2/(2*m) = -(4*a*m) := by dsimp [a]; field_simp; ring
  refine ⟨by exact_mod_cast hm',?_,?_⟩
  · rw [hid1, Real.exp_neg, one_div]
    apply inv_anti₀ (by norm_num)
    apply (show (2:ℝ) ≤ 8/3 by norm_num).trans (hExp.trans (Real.exp_le_exp.mpr ?_))
    nlinarith only [mul_nonneg ha.le hm'.le]
  · intro hq
    have hqr : (0:ℝ) < q := by exact_mod_cast hq
    let t := (m:ℝ)/q
    have ht : 0 < t := div_pos hm' hqr
    have hCt : C ≤ t := (le_div_iff₀ hqr).mpr (le_trans (by nlinarith only [zero_le_one.trans hC] : C*q ≤ C*((q:ℝ)+1)) hm)
    have hqt : (q:ℝ)*t = m := by dsimp [t]; field_simp
    have hlog' : Real.log (K*t) ≤ a*t := by
      rw [Real.log_mul hK.ne' ht.ne']
      exact ((div_lt_iff₀ ht).mp (hC₀ _ (hC₀'.trans hCt))).le
    have hqm : (q:ℝ) ≤ m := by nlinarith only [hC.trans hCt,hqt, mul_nonneg hqr.le (sub_nonneg.mpr (hC.trans hCt))]
    have hqm' : q ≤ m := by exact_mod_cast hqm
    have hqn : q ≤ 4*M*m := hqm'.trans (Nat.le_mul_of_pos_left m (by omega))
    have hface : (faceCapacity (4*M*m) q : ℝ) ≤ Real.exp (a*m) := by
      apply (faceCapacity_le_ratio_pow hq hqn).trans
      rw [show Real.exp 2 * ((4*M*m:ℕ):ℝ)/q = K*t by dsimp [K,t]; push_cast; ring]
      rw [← Real.exp_log (pow_pos (mul_pos hK ht) q), Real.log_pow, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left hlog' hqr.le
      nlinarith only [h, congrArg (a*·) hqt]
    rw [hid2]
    calc
      _ ≤ Real.exp (a*m) * (Real.exp (a*m) * Real.exp (-(4*a*m))) :=
        mul_le_mul hExp (mul_le_mul_of_nonneg_right hface (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [a]; ring

end LastIterate.Signs
