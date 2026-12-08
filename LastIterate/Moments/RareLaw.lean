module
public import LastIterate.Schedules.Main
import all LastIterate.Lower.AffineTesting
import all LastIterate.Schedules.Main

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence. -/
public section
namespace LastIterate.Moments.Rare
open MeasureTheory Set Real AffineTesting
noncomputable section

@[expose] def p (n : ℕ) : ℝ := 1/n
@[expose] def g (n : ℕ) (M : ℝ) := M/sqrt (2-p n)
@[expose] def slope (n : ℕ) (M : ℝ) (z : Bool) := if z then -(g n M)/sqrt (p n) else g n M
@[expose] def loss (n : ℕ) (M w : ℝ) (z : Bool) := slope n M z*w
@[expose] def eta (n : ℕ) (D M : ℝ) := D/(M*sqrt ((n:ℝ)*log n))

theorem p_range {n : ℕ} (hn : 16≤n) : 0<p n ∧ p n≤1/16 := by
  have h : (16:ℝ)≤n := by exact_mod_cast hn
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) h⟩

@[expose] def bias (n : ℕ) (hn : 16≤n) : Bias :=
  ⟨2*p n-1, by constructor <;> linarith [(p_range hn).1,(p_range hn).2]⟩

noncomputable abbrev μ (n : ℕ) (hn : 16≤n) := law (bias n hn)
noncomputable abbrev draws (n : ℕ) (hn : 16≤n) := sample (bias n hn) n

theorem weights (n : ℕ) (hn : 16≤n) :
    weight (bias n hn) true = p n ∧ weight (bias n hn) false = 1-p n := by
  constructor <;> simp [weight,bias]; ring

theorem integral_formula (n : ℕ) (hn : 16≤n) (f : Bool → ℝ) :
    ∫ z, f z ∂μ n hn = p n*f true + (1-p n)*f false := by
  rw [μ,law,integral_add_measure]
  · simp only [integral_smul_measure,integral_dirac,smul_eq_mul,(weights n hn).1,(weights n hn).2,
      ENNReal.toReal_ofReal (p_range hn).1.le,ENNReal.toReal_ofReal (show 0≤1-p n by linarith [(p_range hn).2])]
  all_goals apply Integrable.smul_measure <;> simp

theorem g_square {n : ℕ} (hn : 16≤n) (M : ℝ) :
    (2-p n)*(g n M)^2=M^2 := by
  have h : 0<2-p n := by linarith [(p_range hn).2]
  rw [g,div_pow,Real.sq_sqrt h.le]
  field_simp

theorem second_moment {n : ℕ} (hn : 16≤n) (M : ℝ) :
    ∫ z, (slope n M z)^2 ∂μ n hn = M^2 := by
  rw [integral_formula,← g_square hn M]
  simp only [slope,↓reduceIte,Bool.false_eq_true,div_pow,neg_sq,Real.sq_sqrt (p_range hn).1.le]
  field_simp [ne_of_gt (p_range hn).1]; ring

theorem mean_slope {n : ℕ} (hn : 16≤n) (M : ℝ) :
    ∫ z, slope n M z ∂μ n hn = g n M*(1-p n-sqrt (p n)) := by
  rw [integral_formula]
  simp only [slope,↓reduceIte,Bool.false_eq_true]
  field_simp [ne_of_gt (sqrt_pos.mpr (p_range hn).1)]
  nlinarith only [Real.sq_sqrt (p_range hn).1.le,
    congrArg (fun x : ℝ ↦ g n M*x) (Real.sq_sqrt (p_range hn).1.le)]

theorem gain_pos {n : ℕ} (hn : 16≤n) {M : ℝ} (hM : 0<M) : 0<g n M :=
  div_pos hM (sqrt_pos.mpr (by linarith [(p_range hn).2]))

theorem mean_lower {n : ℕ} (hn : 16≤n) {M : ℝ} (hM : 0<M) :
    g n M/2 ≤ ∫ z, slope n M z ∂μ n hn := by
  have h : sqrt (p n)≤1/4 := by nlinarith [Real.sq_sqrt (p_range hn).1.le,(p_range hn).2]
  rw [mean_slope]
  nlinarith only [mul_nonneg (gain_pos hn hM).le (show 0≤1-p n-sqrt (p n)-1/2 by linarith [(p_range hn).2])]

theorem population (n : ℕ) (hn : 16≤n) (M w : ℝ) :
    populationRisk (μ n hn) (loss n M) w = (∫ z, slope n M z ∂μ n hn)*w := by
  exact integral_mul_const _ _

theorem minimizer {n : ℕ} (hn : 16≤n) {M : ℝ} (hM : 0<M) (D : ℝ) :
    IsMinOn (populationRisk (μ n hn) (loss n M)) (Icc 0 D) 0 :=
  isMinOn_iff.mpr fun y hy ↦ by
    rw [population,population,mul_zero]
    exact mul_nonneg ((div_nonneg (gain_pos hn hM).le (by norm_num)).trans (mean_lower hn hM)) hy.1

theorem excess {n : ℕ} (hn : 16≤n) {D M : ℝ} (hD : 0≤D) (hM : 0<M) (w : ℝ) :
    excessRisk (Icc 0 D) (μ n hn) (loss n M) w = (∫ z, slope n M z ∂μ n hn)*w := by
  rw [excessRisk,optimalRisk_eq_of_min (show (0:ℝ)∈Icc 0 D from ⟨le_rfl,hD⟩) (minimizer hn hM D),
    population,population,mul_zero,sub_zero]

end
end LastIterate.Moments.Rare
