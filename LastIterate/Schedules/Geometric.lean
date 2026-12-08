module
public import LastIterate.Schedules.Calibration
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Exact finite family exp(A)/128^j, enumerated down to exp(B), inclusive.
Ordinary real logarithms linearize the estimates required at the two horizons. -/
public section
namespace LastIterate.Schedules
open Set Filter
noncomputable abbrev gridCount (A B : ℝ) := ⌊(A-B)/Real.log 128⌋₊ + 1
noncomputable abbrev gridScale (A B : ℝ) (j : Fin (gridCount A B)) := Real.exp (A-j.val*Real.log 128)
theorem grid_scale_exact {A B : ℝ} (j : Fin (gridCount A B)) :
    gridScale A B j = Real.exp A/(128:ℝ)^j.val := by
  rw [gridScale,Real.exp_sub,← Real.log_pow,Real.exp_log (by positivity)]
theorem grid_count_lower {A B : ℝ} : A-B ≤ 128*(gridCount A B : ℝ) := by
  have h₀ := Real.log_pos (show (1:ℝ)<128 by norm_num)
  have h₁ := Real.log_le_sub_one_of_pos (show (0:ℝ)<128 by norm_num)
  have h := Nat.lt_floor_add_one ((A-B)/Real.log 128)
  have hh : (A-B)/Real.log 128 ≤ (gridCount A B:ℝ) := by simpa [gridCount] using h.le
  have hm := (div_le_iff₀ h₀).mp hh
  nlinarith only [hm,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (gridCount A B)),Nat.cast_nonneg (α:=ℝ) (gridCount A B)]

theorem grid_scale_logs {A B : ℝ} (hAB : B≤A) (j : Fin (gridCount A B)) :
    B ≤ Real.log (gridScale A B j) ∧ Real.log (gridScale A B j) ≤ A := by
  have h₀ := Real.log_pos (show (1:ℝ)<128 by norm_num)
  have hj : j.val≤⌊(A-B)/Real.log 128⌋₊ := Nat.lt_succ_iff.mp j.isLt
  have h := (Nat.cast_le.mpr hj).trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hAB) h₀.le))
  rw [gridScale,Real.log_exp]
  exact ⟨by linarith only [(le_div_iff₀ h₀).mp h],by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) h₀.le]⟩

theorem gridScale_sep {A B : ℝ} {i j : Fin (gridCount A B)} (h : i<j) :
    96*gridScale A B j≤gridScale A B i := by
  have hj : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from h)
  have h₀ := Real.log_pos (show (1:ℝ)<128 by norm_num)
  have hl : Real.log 128+(A-j.val*Real.log 128)≤A-i.val*Real.log 128 := by
    nlinarith only [mul_le_mul_of_nonneg_right hj h₀.le]
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_add,Real.exp_log (by norm_num)] at he
  exact (mul_le_mul_of_nonneg_right (by norm_num : (96:ℝ)≤128) (Real.exp_pos _).le).trans he

noncomputable def logarithmic_grid {n : ℕ} {L S A B : ℝ} {poly : Prop}
    (hn : 0<(n:ℝ)) (hL : 0<L) (hAB : B≤A) (hbig : L≤16*(A-B))
    (hup : A≤ -Real.log 4) (hcut : Real.log 6<S+B)
    (henergy : Real.log L ≤Real.log n+2*B)
    (hpoly : poly → 131072≤A-B ∧ 260≤Real.log n ∧ Real.log n+2*A≤Real.log (Real.log n)) :
    Grid n L (Real.exp S) poly where
  J := gridCount A B
  positive := Nat.succ_pos _
  scale := gridScale A B
  pos := fun _ ↦ Real.exp_pos _
  upper j := by
    have h := (grid_scale_logs hAB j).2.trans hup
    rw [← Real.log_inv,← one_div] at h
    exact (Real.log_le_log_iff (Real.exp_pos _) (by norm_num)).mp h
  cut j := by
    have h := (grid_scale_logs hAB j).1
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    apply (Real.log_lt_log_iff (by norm_num) (mul_pos (Real.exp_pos _) (Real.exp_pos _))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith
  sep := fun _ _ h ↦ gridScale_sep h
  many := by linarith only [hbig,grid_count_lower (A:=A) (B:=B)]
  energy j := by
    apply (Real.log_le_log_iff hL (mul_pos hn (sq_pos_of_pos (Real.exp_pos _)))).mp
    rw [Real.log_mul hn.ne' (sq_pos_of_pos (Real.exp_pos _)).ne',Real.log_pow]; push_cast
    linarith only [henergy,(grid_scale_logs hAB j).1]
  polynomial hp := by
    obtain ⟨hm,hl,he⟩ := hpoly hp
    refine ⟨by linarith only [hm,grid_count_lower (A:=A) (B:=B)],hl,?_⟩
    intro j
    apply (Real.log_le_log_iff (mul_pos hn (sq_pos_of_pos (Real.exp_pos _))) (by linarith : 0<Real.log n)).mp
    rw [Real.log_mul hn.ne' (sq_pos_of_pos (Real.exp_pos _)).ne',Real.log_pow]; push_cast
    linarith only [he,(grid_scale_logs hAB j).2]
end LastIterate.Schedules
