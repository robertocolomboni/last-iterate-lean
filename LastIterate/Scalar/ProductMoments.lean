module

public import LastIterate.Tracking.MomentBound
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating an affine exponential tail, with every real moment p≥1 -/
public section
namespace LastIterate.Scalar.Product
open Set Filter MeasureTheory Real
open scoped ENNReal NNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Apply the existing finite layer integration to the square root of the
positive part. Its order 2p gives a linear-in-p bound for the exponential
tail. The finite essential bound enters no constant. -/
theorem lp_affine_tail {X : Ω → ℝ} (hm : Measurable X) (hX : ∀ ω,0≤X ω)
    {M A B : ℝ} (hM : ∀ᵐ ω ∂P,X ω≤M) (hA : 0≤A) (hB : 0<B)
    (htail : ∀ t : ℝ,0<t → P.real {ω | A+B*t<X ω}≤exp (-t))
    (p : ℝ≥0) (hp : 1≤p) :
    MemLp X p P ∧ lpNorm X p P ≤ A+B*(2048*p) := by
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := by linarith
  have hp' : (1:ℝ≥0∞)≤p := by exact_mod_cast hp
  let Y ω := max ((X ω-A)/B) 0
  let U ω := sqrt (Y ω)
  have hY ω : 0≤Y ω := le_max_right .. 
  have hYm : Measurable Y := ((hm.sub_const A).div_const B).max measurable_const
  have hUm : Measurable U := hYm.sqrt
  let N := max ((M-A)/B) 0
  have hNY : ∀ᵐ ω ∂P,Y ω≤N := hM.mono (fun w h ↦ max_le_max (by gcongr) le_rfl)
  have hNU : ∀ᵐ ω ∂P,U ω≤sqrt N := hNY.mono (fun w h ↦ sqrt_le_sqrt h)
  have hUt (a : ℝ) (ha : 4≤a) : P[({w | a≤U w}.indicator (fun _ ↦ (1:ℝ))) | ⊥] ≤ᵐ[P]
      fun _ ↦ exp (-(9/512)*a^2) := by
    rw [condExp_bot,integral_indicator_const _ (measurableSet_le measurable_const hUm)]
    apply Eventually.of_forall
    intro ω
    simp only [smul_eq_mul,mul_one]
    have ht : 0<a^2/2 := by positivity [show 0<a by linarith]
    apply ((measureReal_mono ?_).trans (htail _ ht)).trans (exp_le_exp.mpr (by nlinarith only [sq_nonneg a]))
    intro v hv
    have hav : a≤sqrt (Y v) := hv
    have hlt : a^2/2<Y v := by
      nlinarith only [sq_sqrt (hY v),pow_le_pow_left₀ (by linarith : 0≤a) hav 2,ht]
    have hh := (lt_max_iff.mp hlt).resolve_right (not_lt.mpr ht.le)
    have hdiv := (lt_div_iff₀ hB).mp hh
    change A+B*(a^2/2)<X v
    linarith
  have hUraw := condExp_moment_of_tracking_tail (m := ⊥) bot_le hUm (fun w ↦ sqrt_nonneg _) hNU hUt
    (p := 2*(p:ℝ)) (by linarith)
  rw [condExp_bot] at hUraw
  obtain ⟨ω,hint⟩ := hUraw.exists
  change (∫ w,U w^(2*(p:ℝ)) ∂P) ≤ (32*sqrt (2*p))^(2*(p:ℝ)) at hint
  have he (w : Ω) : U w^(2*(p:ℝ))=Y w^(p:ℝ) := by
    rw [rpow_mul (sqrt_nonneg _),rpow_two,sq_sqrt (hY w)]
  have he' : (32*sqrt (2*p))^(2*(p:ℝ)) = (2048*(p:ℝ))^(p:ℝ) := by
    rw [rpow_mul (by positivity),rpow_two,mul_pow,sq_sqrt (by positivity)]
    norm_num; ring_nf
  simp_rw [he,he'] at hint
  have hpN : p≠0 := by exact ne_of_gt (zero_lt_one.trans_le hp)
  have hYlp : lpNorm Y p P ≤ 2048*p := by
    rw [lpNorm_nnreal_eq_integral_norm_rpow hpN hYm.aestronglyMeasurable]
    simp only [Real.norm_of_nonneg (hY _)]
    apply (rpow_le_rpow (integral_nonneg (fun w ↦ rpow_nonneg (hY w) _)) hint (inv_nonneg.mpr hp0.le)).trans_eq
    rw [← rpow_mul (by positivity),mul_inv_cancel₀ hp0.ne',rpow_one]
  have hYL : MemLp Y p P := memLp_of_bounded (hNY.mono (fun w h ↦ (⟨hY w,h⟩ : Y w∈Icc 0 N)))
    hYm.aestronglyMeasurable _
  have hXL : MemLp X p P := memLp_of_bounded (hM.mono (fun w h ↦ (⟨hX w,h⟩ : X w∈Icc 0 M)))
    hm.aestronglyMeasurable _
  have hf : MemLp (fun _ : Ω ↦ A) p P := memLp_const _
  have hby := hYL.const_smul B
  refine ⟨hXL,(lpNorm_mono_real (hf.add hby) (fun w ↦ ?_)).trans
    ((lpNorm_add_le hf (g := B • Y) hp').trans ?_)⟩
  · change ‖X w‖≤A+B*Y w
    rw [Real.norm_of_nonneg (hX w)]
    have ht := (div_le_iff₀ hB).mp (show (X w-A)/B≤Y w from le_max_left ..)
    linarith
  · rw [lpNorm_const_smul,lpNorm_const (by exact_mod_cast hpN) (NeZero.ne _) A,
      Real.norm_of_nonneg hA,coe_nnNorm,Real.norm_of_nonneg hB.le,probReal_univ,one_rpow,mul_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hYlp hB.le) _

end LastIterate.Scalar.Product
