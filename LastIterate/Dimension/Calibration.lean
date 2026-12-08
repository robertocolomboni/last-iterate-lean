module
public import LastIterate.Dimension.Delay
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! Exact horizon, dimension, and natural-floor arithmetic. -/
public section
namespace LastIterate.Dimension
open Real
noncomputable section

@[expose] def cutoff (n : ℕ) (η : ℝ) := max 1 (min (n:ℝ) ((η⁻¹)^2))
@[expose] def height (d : ℕ) (x : ℝ) := min (d:ℝ) (1+log x)
@[expose] def phasesFor (d : ℕ) (x : ℝ) := min ((d-1)/2) ⌊log x/log 100⌋₊

theorem cutoff_one (n : ℕ) (η : ℝ) : 1≤cutoff n η := le_max_left ..
theorem cutoff_le_n {n : ℕ} (hn : 0<n) (η : ℝ) : cutoff n η≤n := by
  exact max_le (by exact_mod_cast hn) (min_le_left ..)
theorem cutoff_le_inv {n : ℕ} {η : ℝ} (hη : 0<η) (he : η≤1) : cutoff n η≤(η⁻¹)^2 := by
  refine max_le ?_ (min_le_right ..)
  have hi : 1≤η⁻¹ := (one_le_inv₀ hη).mpr he
  nlinarith only [hi,sq_nonneg (η⁻¹-1)]
theorem height_one {d : ℕ} {x : ℝ} (hd : 0<d) (hx : 1≤x) : 1≤height d x :=
  le_min (by exact_mod_cast hd) (by linarith only [log_nonneg hx])
theorem height_mono (d : ℕ) {x y : ℝ} (hx : 0<x) (hxy : x≤y) : height d x≤height d y :=
  min_le_min_left _ (by linarith only [log_le_log hx hxy])

theorem calibration {d : ℕ} (hd : 3≤d) {x : ℝ} (hx : 100≤x) :
    let k := phasesFor d x
    1≤k ∧ 2*k+1≤d ∧ (steps k:ℝ)≤x ∧ height d x≤200*k := by
  let y := log x/log 100
  have hp : 0<log 100 := log_pos (by norm_num)
  have h99 : log 100≤99 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  have hx' : 0<x := lt_of_lt_of_le (by norm_num) hx
  have hy : 1≤y := (one_le_div hp).mpr (log_le_log (by norm_num) hx)
  let l := ⌊y⌋₊
  let q := (d-1)/2
  have hl : 1≤l := (Nat.one_le_floor_iff _).mpr hy
  have hql : 1≤q := by dsimp [q]; omega
  have hdim : d≤4*q := by dsimp [q]; omega
  have hdq : 2*q+1≤d := by dsimp [q]; omega
  have hfloor : y≤2*l := by
    have hl' : (1:ℝ)≤l := by exact_mod_cast hl
    linarith only [Nat.lt_floor_add_one y,hl']
  have hlog : log x=y*log 100 := (div_mul_cancel₀ _ hp.ne').symm
  have hg : 1+log x≤200*l := by
    rw [hlog]
    nlinarith only [hy,hfloor,mul_le_mul_of_nonneg_left h99 (show 0≤y by linarith)]
  change 1≤min q l ∧ 2*min q l+1≤d ∧ (steps (min q l):ℝ)≤x ∧ height d x≤200*(min q l:ℕ)
  refine ⟨le_min hql hl,by omega,?_,?_⟩
  · have hf : ((min q l:ℕ):ℝ)≤y := (Nat.cast_le.mpr (min_le_right q l)).trans (Nat.floor_le (by linarith : 0≤y))
    have hpow : (100:ℝ)^(min q l)≤x := by
      apply (log_le_log_iff (by positivity) hx').mp
      rw [log_pow,hlog]
      exact mul_le_mul_of_nonneg_right hf hp.le
    have hs := steps_formula (min q l)
    have hpos : 0<(100:ℕ)^(min q l) := by positivity
    have hsteps : steps (min q l)≤100^(min q l) := by omega
    exact (show (steps (min q l):ℝ)≤(100:ℝ)^(min q l) by exact_mod_cast hsteps).trans hpow
  · rcases le_total q l with h|h
    · rw [min_eq_left h]
      apply (min_le_left ..).trans
      have hdim' : (d:ℝ)≤4*q := by exact_mod_cast hdim
      linarith only [hdim',Nat.cast_nonneg (α:=ℝ) q]
    · rw [min_eq_right h]; exact (min_le_right ..).trans hg

theorem height_small {d : ℕ} {x : ℝ} (hx : 1≤x) (h : d≤2 ∨ x<10000) : height d x≤200 := by
  rcases h with h|h
  · exact (min_le_left ..).trans (by exact_mod_cast (show d≤200 by omega))
  · apply (min_le_right ..).trans
    have hl := log_le_log (zero_lt_one.trans_le hx) h.le
    rw [show (10000:ℝ)=100^2 by norm_num,log_pow] at hl
    have h99 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)
    norm_num at hl h99 ⊢
    linarith

end
end LastIterate.Dimension
