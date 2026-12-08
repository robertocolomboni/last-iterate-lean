module
public import LastIterate.Schedules.JointLaw
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import all LastIterate.Lower.AffineTesting
import all LastIterate.Schedules.Walk
import all LastIterate.Schedules.JointLaw
/-! Exact product likelihood ratios for actual altered signs (4299–4304).
The seed factor cancels because both laws have the same seed marginal. -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory ProbabilityTheory InformationTheory AffineTesting
open scoped BigOperators ProbabilityTheory ENNReal
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U] {n : ℕ}

noncomputable abbrev atomRatio (Q P : Measure X) (x : X) := Q.real {x} / P.real {x}

theorem atom_withDensity [Fintype X] [MeasurableSingletonClass X]
    (Q P : Measure X) [IsFiniteMeasure Q] [IsFiniteMeasure P] (hac : Q ≪ P) :
    P.withDensity (fun x ↦ ENNReal.ofReal (atomRatio Q P x)) = Q := by
  apply Measure.ext_of_singleton
  intro x
  rw [withDensity_apply _ (measurableSet_singleton _),lintegral_singleton,
    ← ofReal_measureReal (μ:=P) (s:={x}),← ofReal_measureReal (μ:=Q) (s:={x}),
    ← ENNReal.ofReal_mul (div_nonneg measureReal_nonneg measureReal_nonneg)]
  congr 1
  by_cases h : P.real {x} = 0
  · have h0 : P {x} = 0 := by rw [← ofReal_measureReal (μ:=P),h,ENNReal.ofReal_zero]
    simp [h,measureReal_def,hac h0]
  · exact div_mul_cancel₀ _ h

theorem log_ae_of_density (Q P : Measure X) [IsFiniteMeasure P] {f : X → ℝ}
    (hm : Measurable f) (hf : ∀ x,0 ≤ f x) (hq : P.withDensity (fun x ↦ ENNReal.ofReal (f x)) = Q) :
    llr Q P =ᵐ[Q] fun x ↦ Real.log (f x) := by
  have hac : Q ≪ P := hq ▸ withDensity_absolutelyContinuous _ _
  apply hac.ae_eq
  have hd := P.rnDeriv_withDensity hm.ennreal_ofReal
  rw [hq] at hd
  filter_upwards [hd] with x hx
  rw [llr, hx,ENNReal.toReal_ofReal (hf x)]

theorem atom_kl [Fintype X] [MeasurableSingletonClass X]
    (Q P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (hac : Q ≪ P) :
    klDiv Q P = ENNReal.ofReal (∑ x,Q.real {x} * Real.log (atomRatio Q P x)) := by
  have he := log_ae_of_density Q P (measurable_of_finite (atomRatio Q P))
    (fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) (atom_withDensity Q P hac)
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,integral_congr_ae he,integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

noncomputable abbrev odds (r : Bias) := (1+r.val)/(1-r.val)
noncomputable abbrev baseWeight (r : Bias) (b : Bool) := weight (AffineTesting.flip r) b
theorem baseWeight_pos (r : Bias) (hr : |r.val|<1) (b : Bool) : 0<baseWeight r b := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
  cases b <;> simp [baseWeight,weight,AffineTesting.flip] <;> linarith
theorem product_atom (r : Fin n → Bias) (z : Fin n → Bool) :
    (productLaw r).real {z} = ∏ i,baseWeight (r i) (z i) := by
  simp only [productLaw,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ ↦ law_atom _ _)
theorem mask_ac (r : Bias) (hr : |r.val|<1) (k : Mask n) : maskLaw r k ≪ iid r n := by
  intro S hS
  have h : S=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzero : (iid r n) {z} = 0 := measure_mono_null (singleton_subset_iff.mpr hz) hS
    have hpos : 0<(iid r n).real {z} := (product_atom (fun _ ↦ r) z) ▸ Finset.prod_pos (fun i _ ↦ baseWeight_pos r hr (z i))
    simp only [measureReal_def,hzero,ENNReal.toReal_zero,lt_self_iff_false] at hpos
  simp [h]

theorem log_weight_ratio (r : Bias) (hr : |r.val|<1) (b : Bool) :
    Real.log (baseWeight (AffineTesting.flip r) b / baseWeight r b) = Signs.sign b * Real.log (odds r) := by
  have hh := abs_lt.mp hr
  cases b
  · have he : baseWeight (AffineTesting.flip r) false / baseWeight r false = (odds r)⁻¹ := by
      simp [baseWeight,weight,AffineTesting.flip,odds]; field_simp
    rw [he,Real.log_inv]; simp [Signs.sign]
  · have he : baseWeight (AffineTesting.flip r) true / baseWeight r true = odds r := by
      simp [baseWeight,weight,AffineTesting.flip,odds,sub_eq_add_neg]; field_simp
    rw [he]; simp [Signs.sign]

theorem mask_log_ratio (r : Bias) (hr : |r.val|<1) (k : Mask n) (z : Fin n → Bool) :
    Real.log (atomRatio (maskLaw r k) (iid r n) z) =
      ∑ i, if k i then Signs.sign (z i) * Real.log (odds r) else 0 := by
  have hp (i : Fin n) : 0<baseWeight (masked r k i) (z i) := by
    unfold masked; split
    · apply baseWeight_pos; simpa [AffineTesting.flip] using hr
    · exact baseWeight_pos r hr _
  rw [atomRatio,product_atom,product_atom,← Finset.prod_div_distrib,
    Real.log_prod fun i _ ↦ (div_pos (hp i) (baseWeight_pos r hr _)).ne']
  apply Finset.sum_congr rfl
  intro i _
  cases h : k i
  · simp [masked,h]
  · simpa [masked,h] using log_weight_ratio r hr (z i)

theorem mask_entropy (r : Bias) (hr : |r.val|<1) (k : Mask n) :
    (∫ z, Real.log (atomRatio (maskLaw r k) (iid r n) z) ∂maskLaw r k) =
      maskCount k * (r.val*Real.log (odds r)) := by
  simp only [mask_log_ratio r hr,maskCount,Finset.sum_mul]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro i _
  cases h : k i
  · simp
  · simp only [↓reduceIte,one_mul]
    rw [integral_mul_const]
    have hm := measurePreserving_eval (fun i ↦ signLaw (masked r k i)) i
    have hh := integral_push hm Signs.sign (measurable_of_finite _)
    rw [sign_mean] at hh
    change (∫ z,Signs.sign (z i) ∂maskLaw r k) = -(masked r k i).val at hh
    rw [hh]; simp only [masked,h,↓reduceIte,AffineTesting.flip,neg_neg]
end LastIterate.Schedules
