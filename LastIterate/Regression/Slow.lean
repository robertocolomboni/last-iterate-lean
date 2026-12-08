module
public import LastIterate.Regression.Experiment
import Mathlib.Algebra.Order.Ring.Pow

/-! The deterministic bias witness uses a genuine probability law on the
square and the exact update selected by the algorithm. -/
@[expose] public section
namespace LastIterate.Regression
open Set MeasureTheory Scalar Real
noncomputable def gain : Method → ℝ → ℝ
  | .false,t => 1-t
  | .true,t => 1/(1+t)
theorem gain_range (m : Method) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    gain m t∈Icc (1-t) 1 := by
  cases m with
  | false => exact ⟨le_rfl,by dsimp [gain]; linarith [ht.1]⟩
  | true =>
    have hd : 0<1+t := by linarith [ht.1]
    exact ⟨(le_div_iff₀ hd).mpr (by nlinarith [sq_nonneg t]),(div_le_iff₀ hd).mpr (by linarith [ht.1])⟩
theorem slow_step (m : Method) (η : ℝ) (a w : State) (hw : 0≤(w:ℝ))
    (ht : η*(a:ℝ)^2∈Icc (0:ℝ) 1) :
    (step m η w (a,zero):ℝ) = gain m (η*(a:ℝ)^2)*w := by
  have hg := gain_range m ht
  have h₀ : 0≤gain m (η*(a:ℝ)^2) := by linarith [hg.1,ht.2]
  have hmem : gain m (η*(a:ℝ)^2)*(w:ℝ)∈I := ⟨by linarith [mul_nonneg h₀ hw],
    (mul_le_mul hg.2 w.2.2 hw (by norm_num)).trans_eq (by ring)⟩
  cases m with
  | false =>
    change (clip ((w:ℝ)-η*slope w (a,zero)):ℝ)=_
    rw [show (w:ℝ)-η*slope w (a,zero)=gain .explicit (η*(a:ℝ)^2)*w by dsimp [slope,gain,zero]; ring]
    exact clip_of_mem hmem
  | true =>
    change (clip (((w:ℝ)+η*a*0)/(1+η*(a:ℝ)^2)):ℝ)=_
    rw [show ((w:ℝ)+η*a*0)/(1+η*(a:ℝ)^2)=gain .implicit (η*(a:ℝ)^2)*w by dsimp [gain]; ring]
    exact clip_of_mem hmem

theorem slow_iterate (m : Method) (η : ℝ) (a : State) (ht : η*(a:ℝ)^2∈Icc (0:ℝ) 1) (k : ℕ) :
    (((step m η · (a,zero))^[k] start):ℝ)=gain m (η*(a:ℝ)^2)^k := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    have hg := gain_range m ht
    have h₀ : 0≤gain m (η*(a:ℝ)^2) := by linarith [ht.2,hg.1]
    rw [Function.iterate_succ_apply',slow_step m η a _ (ih.ge.trans' (pow_nonneg h₀ _)) ht,ih]
    exact (pow_succ' _ k).symm

theorem slow_witness (m : Method) {η : ℝ} (hη : 0<η) {n : ℕ} (hn : 0<n) :
    min 1 (1/(n*η))/16 ≤ worst m η n := by
  let q : ℝ := min 1 (1/(2*n*η))
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hq₀ : 0≤q := le_min (by norm_num) (by positivity)
  have hq₁ : q≤1 := min_le_left .. 
  have hq₂ : 2*n*η*q≤1 := by
    have h := (le_div_iff₀ (show 0<2*(n:ℝ)*η by positivity)).mp (show q≤1/(2*n*η) from min_le_right ..)
    linarith
  have hq₃ : min 1 (1/(n*η))≤2*q := by
    rw [show 2*q = min 2 (1/(n*η)) by dsimp [q]; rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]; field_simp]
    exact min_le_min_right _ (by norm_num)
  let a : State := ⟨sqrt q,by linarith [sqrt_nonneg q],by nlinarith [sq_sqrt hq₀,sqrt_nonneg q]⟩
  have ha : (a:ℝ)^2=q := sq_sqrt hq₀
  have ht : η*(a:ℝ)^2∈Icc (0:ℝ) 1 := by
    rw [ha]; constructor
    · positivity
    · nlinarith only [hq₂,mul_nonneg (sub_nonneg.mpr hn₁) (mul_nonneg hη.le hq₀)]
  have hg := gain_range m ht
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr ht.2) hg.1 n
  have hb := one_add_mul_le_pow (a := -(η*(a:ℝ)^2)) (by linarith [ht.2]) n
  have ht₁ : 1/2 ≤ gain m (η*(a:ℝ)^2)^n := by
    rw [←sub_eq_add_neg] at hb
    rw [ha] at hp hb ⊢; linarith only [hq₂,hp,hb]
  let z : Obs := (a,zero)
  let μ := Measure.dirac z
  have hr (v : ℝ) : populationRisk μ loss v = (v*(a:ℝ))^2/2 := by
    simp [μ,populationRisk,z,loss,zero]
  have hm : IsMinOn (populationRisk μ loss) I 0 := by
    apply isMinOn_iff.mpr; intro v _; rw [hr,hr]; nlinarith only [sq_nonneg (v*(a:ℝ))]
  have he : expected μ m η n = (gain m (η*(a:ℝ)^2)^n)^2*q/2 := by
    rw [expected,mean_dirac _ _ _ (gap_continuous μ),excessRisk,optimalRisk_eq_of_min (show (0:ℝ)∈I from zero.2) hm,hr,hr]
    have hi : (((step m η · z)^[n] start):ℝ)=gain m (η*(a:ℝ)^2)^n := slow_iterate m η a ht n
    rw [hi,mul_pow,ha]; ring
  apply le_trans _ (le_worst μ m η n)
  rw [he]
  have hpow : (1/2:ℝ)^2 ≤ (gain m (η*(a:ℝ)^2)^n)^2 := pow_le_pow_left₀ (by norm_num) ht₁ 2
  nlinarith only [hq₃,mul_le_mul_of_nonneg_right hpow hq₀]

end LastIterate.Regression
