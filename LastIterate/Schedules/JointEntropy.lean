module
public import LastIterate.Schedules.Likelihood
import all LastIterate.Schedules.JointLaw
/-! Relative entropy of the full common-seed experiment, as the actual
mathlib divergence, and the paper's quadratic upper bound (4299–4305). -/
public section
namespace LastIterate.Schedules
open MeasureTheory ProbabilityTheory AffineTesting InformationTheory Set
open scoped ProbabilityTheory ENNReal BigOperators
variable {U : Type*} [MeasurableSpace U] {n : ℕ}

theorem finite_comp_integrable {V X : Type*} [MeasurableSpace X] [MeasurableSpace V]
    [Fintype V] [MeasurableSingletonClass V] (ν : Measure X) [IsFiniteMeasure ν]
    {f : X → V} (hf : Measurable f) (g : V → ℝ) : Integrable (fun x ↦ g (f x)) ν := by
  apply (integrable_const (∑ v, |g v|)).mono' ((measurable_of_finite g).comp hf).aestronglyMeasurable
  exact ae_of_all _ fun x ↦ (Real.norm_eq_abs _).le.trans (Finset.single_le_sum (f:=fun v ↦ |g v|)
    (fun v _ ↦ abs_nonneg _) (Finset.mem_univ (f x)))

noncomputable abbrev likelihood (r : Bias) (k : U → Mask n) (u : U) (z : Fin n → Bool) :=
  atomRatio (maskLaw r (k u)) (iid r n) z

theorem likelihood_meas (r : Bias) (k : U → Mask n) (hk : Measurable k) :
    Measurable (Function.uncurry (likelihood r k)) := by
  let g (v : Mask n × (Fin n → Bool)) := atomRatio (maskLaw r v.1) (iid r n) v.2
  change Measurable (g ∘ (fun y : U × (Fin n → Bool) ↦ (k y.1,y.2)))
  exact (measurable_of_finite g).comp ((hk.comp measurable_fst).prodMk measurable_snd)

theorem joint_density (ν : Measure U) [IsProbabilityMeasure ν] (r : Bias) (hr : |r.val|<1)
    (k : U → Mask n) (hk : Measurable k) :
    (ν.prod (iid r n)).withDensity (fun y ↦ ENNReal.ofReal (likelihood r k y.1 y.2)) = maskedJoint ν r k hk := by
  let K := Kernel.const U (iid r n)
  let f (u : U) (z : Fin n → Bool) := ENNReal.ofReal (likelihood r k u z)
  have hm : Measurable (Function.uncurry f) := (likelihood_meas r k hk).ennreal_ofReal
  have he : K.withDensity f = maskKernel r k hk := by
    ext1 u
    rw [Kernel.withDensity_apply _ hm]
    exact atom_withDensity (maskLaw r (k u)) (iid r n) (mask_ac r hr _)
  have : IsSFiniteKernel (K.withDensity f) := he ▸ inferInstanceAs (IsSFiniteKernel (maskKernel r k hk))
  change _ = ν ⊗ₘ maskKernel r k hk
  rw [← he,Measure.compProd_withDensity hm,show ν ⊗ₘ K = ν.prod (iid r n) from Measure.compProd_const]

theorem joint_entropy (ν : Measure U) [IsProbabilityMeasure ν] (r : Bias) (hr : |r.val|<1)
    (k : U → Mask n) (hk : Measurable k) :
    klDiv (maskedJoint ν r k hk) (ν.prod (iid r n)) =
      ENNReal.ofReal ((∫ u, maskCount (k u) ∂ν) * (r.val*Real.log (odds r))) := by
  let P := ν.prod (iid r n)
  let Q := maskedJoint ν r k hk
  let f := Function.uncurry (likelihood r k)
  have hm : Measurable f := likelihood_meas r k hk
  have hd : P.withDensity (fun y ↦ ENNReal.ofReal (f y)) = Q := joint_density ν r hr k hk
  have hac : Q ≪ P := hd ▸ withDensity_absolutelyContinuous _ _
  have he := log_ae_of_density Q P hm (fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) hd
  have hi : Integrable (fun y ↦ Real.log (f y)) Q :=
    finite_comp_integrable Q ((hk.comp measurable_fst).prodMk measurable_snd)
      (fun v : Mask n × (Fin n → Bool) ↦ Real.log (atomRatio (maskLaw r v.1) (iid r n) v.2))
  have hint := Measure.integral_compProd (κ:=maskKernel r k hk) hi
  change (∫ y,Real.log (f y) ∂Q) = ∫ u, ∫ z,Real.log (atomRatio (maskLaw r (k u)) (iid r n) z) ∂maskLaw r (k u) ∂ν at hint
  simp_rw [mask_entropy r hr] at hint
  rw [integral_mul_const] at hint
  change klDiv Q P = _
  rw [klDiv_of_ac_of_integrable hac (hi.congr he.symm),integral_congr_ae he,hint]
  simp

theorem log_odds_bounds (r : Bias) (h₀ : 0≤r.val) (h₁ : r.val≤1/4) :
    0≤Real.log (odds r) ∧ Real.log (odds r)≤3*r.val := by
  have hd : 0<1-r.val := by linarith
  have h1 : 1≤odds r := (le_div_iff₀ hd).mpr (by linarith)
  refine ⟨Real.log_nonneg h1,(Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one h1)).trans ?_⟩
  change (1+r.val)/(1-r.val)-1 ≤ _
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

namespace Prescription
variable (p : Prescription U)
theorem selected_entropy (ν : Measure U) [IsProbabilityMeasure ν] (n : ℕ) (s : ℝ)
    (r : Bias) (hr : 0<r.val) (hr' : r.val≤1/4) :
    let m := ∫ u,blockLength p.γ n s r.val hr u ∂ν
    klDiv (p.auxJoint ν n s r hr) (ν.prod (iid r n)) = ENNReal.ofReal (m*r.val*Real.log (odds r)) ∧
    m*r.val*Real.log (odds r) ≤ 3*m*r.val^2 := by
  dsimp only
  have m₀ := integral_nonneg (μ:=ν) (fun u ↦ (length_range p.γ n s r.val hr u).1)
  constructor
  · rw [joint_entropy _ _ (by rw [abs_of_pos hr]; linarith)]
    simp only [selected_count,mul_assoc]
  · have h := mul_le_mul_of_nonneg_left (log_odds_bounds r hr.le hr').2 (mul_nonneg m₀ hr.le)
    linarith only [h]
end Prescription
end LastIterate.Schedules
