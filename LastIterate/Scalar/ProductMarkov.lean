module

public import LastIterate.Scalar.ProductMoments
public import LastIterate.Panel.LocalMotion
import Mathlib.Tactic.Linarith

/-! # Markov at the exponential multiple of the actual Lp bound -/
public section
namespace LastIterate.Scalar.Product
open Set Filter MeasureTheory Real
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lp_markov {X : Ω → ℝ} (hm : Measurable X) (hX : ∀ ω,0≤X ω)
    (p : ℝ≥0) (hp : 1≤p) (hi : MemLp X p P) {b : ℝ} (hb : 0≤b) (h : lpNorm X p P≤b) :
    P.real {ω | exp 1*b<X ω} ≤ exp (-(p:ℝ)) := by
  have hpN : p≠0 := (zero_lt_one.trans_le hp).ne'
  have hp' : 0<(p:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hp)
  rcases eq_or_lt_of_le hb with rfl | hb
  · have hzero := (lpNorm_eq_zero hi (by exact_mod_cast hpN)).mp (le_antisymm h (lpNorm_nonneg ..))
    have hz : P {ω | 0<X ω}=0 := by
      apply measure_mono_null _ (ae_iff.mp hzero)
      intro w hw
      exact (show 0<X w from hw).ne'
    simp only [mul_zero,measureReal_def,hz,ENNReal.toReal_zero]
    positivity
  have hi' : Integrable (fun w ↦ X w^(p:ℝ)) P := by
    simpa only [ENNReal.coe_toReal,Real.norm_of_nonneg (hX _)] using hi.integrable_norm_rpow'
  have he : (∫ w,X w^(p:ℝ) ∂P) ≤ b^(p:ℝ) := by
    rw [lpNorm_nnreal_eq_integral_norm_rpow hpN hm.aestronglyMeasurable] at h
    simp only [Real.norm_of_nonneg (hX _)] at h
    have h' := rpow_le_rpow (rpow_nonneg (integral_nonneg (fun w ↦ rpow_nonneg (hX w) _)) _) h hp'.le
    rwa [← rpow_mul (integral_nonneg (fun w ↦ rpow_nonneg (hX w) _)),inv_mul_cancel₀ hp'.ne',rpow_one] at h'
  have hcond : P[fun w ↦ X w^(p:ℝ) | ⊥] ≤ᵐ[P] fun _ ↦ b^(p:ℝ) := by
    rw [condExp_bot]; exact .of_forall (fun _ ↦ he)
  have ht := Panel.condExp_moment_tail hm hX hb hp' hi' hcond
  rw [condExp_bot,integral_indicator_const _ (measurableSet_le measurable_const hm)] at ht
  obtain ⟨ω,ht⟩ := ht.exists
  exact (measureReal_mono (show {w | exp 1*b<X w}⊆{w | exp 1*b≤X w} from fun w hw ↦ (show exp 1*b<X w from hw).le)).trans
    (by simpa only [smul_eq_mul,mul_one] using ht)

theorem rates_of_moments {X : Ω → ℝ} (hm : Measurable X) (hX : ∀ ω,0≤X ω)
    {K A B : ℝ} (hK : 0≤K) (hA : 0≤A) (hB : 0≤B)
    (h : ∀ p : ℝ≥0,1≤p → MemLp X p P ∧ lpNorm X p P≤K*(A+p*B)) :
    (∫ ω,X ω ∂P) ≤ (exp 1*K)*(A+B) ∧
    ∀ δ : ℝ,0<δ → δ<1 → P.real {w | (exp 1*K)*(A+B*log (exp 1/δ))<X w}≤δ ∧
      1-δ≤P.real {w | X w≤(exp 1*K)*(A+B*log (exp 1/δ))} := by
  constructor
  · have h' := (h 1 le_rfl).2
    simp only [NNReal.coe_one,ENNReal.coe_one,one_mul,lpNorm_one_eq_integral_norm hm.aestronglyMeasurable,
      Real.norm_of_nonneg (hX _)] at h'
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg hA hB))
    exact le_mul_of_one_le_left hK (one_le_exp (by norm_num))
  intro δ hδ hδ'
  let p := (max 1 (log (1/δ))).toNNReal
  have hpe : (p:ℝ)=max 1 (log (1/δ)) := Real.coe_toNNReal _ ((by norm_num : (0:ℝ)≤1).trans (le_max_left ..))
  have hpR : (1:ℝ)≤p := hpe.ge.trans' (le_max_left ..)
  have hp : 1≤p := by exact_mod_cast hpR
  have hpD : log (1/δ)≤p := hpe.ge.trans' (le_max_right ..)
  have hc : (p:ℝ)≤log (exp 1/δ) := by
    rw [hpe,log_div (exp_pos _).ne' hδ.ne',log_exp,one_div,log_inv]
    exact max_le (by linarith only [log_nonpos hδ.le hδ'.le]) (by linarith)
  have hmk := lp_markov hm hX p hp (h p hp).1 (b := K*(A+(p:ℝ)*B)) (by positivity) (h p hp).2
  have htail : P.real {w | (exp 1*K)*(A+B*log (exp 1/δ))<X w}≤δ := by
    apply ((measureReal_mono ?_).trans hmk).trans
    · rw [one_div,log_inv] at hpD
      exact (exp_le_exp.mpr (by linarith)).trans_eq (exp_log hδ)
    · intro w hw
      change exp 1*(K*(A+(p:ℝ)*B))<X w
      change (exp 1*K)*(A+B*log (exp 1/δ))<X w at hw
      apply lt_of_le_of_lt _ hw
      rw [← mul_assoc,mul_comm (p:ℝ) B]
      gcongr
  refine ⟨htail,?_⟩
  have hE : {w | X w≤(exp 1*K)*(A+B*log (exp 1/δ))}={w | (exp 1*K)*(A+B*log (exp 1/δ))<X w}ᶜ :=
    Set.ext (fun w ↦ by simp only [mem_ofPred_eq,mem_compl_iff,not_lt])
  rw [hE,probReal_compl_eq_one_sub (measurableSet_lt measurable_const hm)]
  linarith

end LastIterate.Scalar.Product
