module
public import LastIterate.Moments.RareTerminal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Every fixed multiple of the bounded-slope confidence rate fails on this
horizon-dependent iid family. The probability comparison is strict at δ=1/(2n). -/
public section
namespace LastIterate.Moments.Rare
open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

@[expose] def confidence (n : ℕ) : ℝ := 1/(2*n)

theorem confidence_rate_fails {D M C : ℝ} (hD : 0<D) (hM : 0<M) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 16≤n,
      confidence n < (draws n hn).real {z |
        C*(D*M*sqrt (log (exp 1/confidence n)/n)) <
          excessRisk (Icc 0 D) (μ n hn) (loss n M) (walk n D M z n)} := by
  have ht := ((isLittleO_log_rpow_atTop (r := (1:ℝ)/2) (by norm_num)).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have hsmall := ht.eventually_lt_const (show 0<1/(8*C) by positivity)
  filter_upwards [hsmall] with n hnsmall
  intro hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hl := log_one hn
  have hl' : 0<sqrt (log n) := sqrt_pos.mpr (zero_lt_one.trans_le hl)
  have hsn := sqrt_pos.mpr hn'
  change log (n:ℝ)/(n:ℝ)^((1:ℝ)/2)<1/(8*C) at hnsmall
  rw [← sqrt_eq_rpow] at hnsmall
  have hsep := (div_lt_div_iff₀ hsn (show 0<8*C by positivity)).mp hnsmall
  have hid : exp 1/confidence n=exp 1*(2*n) := by rw [confidence]; field_simp
  have hlog : log (exp 1/confidence n)≤4*log n := by
    rw [hid,log_mul (exp_pos _).ne' (by positivity),log_exp,log_mul (by norm_num) hn'.ne']
    linarith only [hl,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hs : sqrt (log (exp 1/confidence n)/n)≤2*sqrt (log n)/sqrt n := by
    rw [sqrt_div' _ hn'.le,div_le_div_iff_of_pos_right hsn]
    refine (sqrt_le_sqrt hlog).trans_eq ?_
    rw [sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt (4:ℝ)=2 by exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  have hrate : C*(D*M*sqrt (log (exp 1/confidence n)/n))<D*M/(4*sqrt (log n)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (mul_nonneg hD.le hM.le)) hC.le).trans_lt ?_
    field_simp
    nlinarith only [hsep,Real.sq_sqrt (zero_le_one.trans hl),
      congrArg (fun x : ℝ ↦ 8*C*x) (Real.sq_sqrt (zero_le_one.trans hl))]
  exact (show confidence n<1/(n:ℝ) from one_div_lt_one_div_of_lt hn' (by linarith)).trans_le
    ((rare_terminal hn hD hM).trans (measureReal_mono (fun z hz ↦ hrate.trans_le hz) (measure_ne_top _ _)))

/-- Collected source claim: exact second moment and mean, population
minimizer, both classical update interpretations, finite-n lower bound,
and genuinely asymptotic failure against fixed positive constants. -/
theorem moments_rare {D M : ℝ} (hD : 0<D) (hM : 0<M) :
    (∀ (n : ℕ) (hn : 16≤n),
      (∫ z, (slope n M z)^2 ∂μ n hn)=M^2 ∧
      g n M/2≤(∫ z, slope n M z ∂μ n hn) ∧
      IsMinOn (populationRisk (μ n hn) (loss n M)) (Icc 0 D) 0 ∧
      (∀ w z, IsMinOn (fun v ↦ (v-(w-eta n D M*slope n M z))^2) (Icc 0 D) (update n D M w z) ∧
        IsMinOn (fun v ↦ loss n M v z+(v-w)^2/(2*eta n D M)) (Icc 0 D) (update n D M w z)) ∧
      1/(n:ℝ)≤(draws n hn).real {z | D*M/(4*sqrt (log n))≤
        excessRisk (Icc 0 D) (μ n hn) (loss n M) (walk n D M z n)}) ∧
    (∀ C : ℝ, 0<C → ∀ᶠ n : ℕ in atTop, ∀ hn : 16≤n,
      confidence n<(draws n hn).real {z | C*(D*M*sqrt (log (exp 1/confidence n)/n))<
        excessRisk (Icc 0 D) (μ n hn) (loss n M) (walk n D M z n)}) :=
  ⟨fun _ hn ↦ ⟨second_moment hn M,mean_lower hn hM,minimizer hn hM D,update_methods hn hD hM,
    rare_terminal hn hD hM⟩, fun _ hC ↦ confidence_rate_fails hD hM hC⟩

end
end LastIterate.Moments.Rare
