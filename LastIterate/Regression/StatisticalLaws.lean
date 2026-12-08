module
public import LastIterate.Regression.RidgeRisk

/-! The concrete one-dimensional bounded-response testing pair used by
Shamir, specialized to B=1, Y=1/2, alpha=p and gamma=p/2. The full
data can be identical under both laws; private learner randomness is
not a way to distinguish those two events. -/
@[expose] public section
namespace LastIterate.Regression.Statistical
open Set MeasureTheory Regression Scalar
noncomputable def half : State := ⟨1/2,by norm_num [I]⟩
noncomputable def base : Obs := (zero,half)
noncomputable def spot (b : Bool) : Obs := (if b then start else half,half)
noncomputable def testLaw (p : unitInterval) (b : Bool) : Measure Obs :=
  ENNReal.ofReal (1-(p:ℝ)) • Measure.dirac base+
  ENNReal.ofReal ((p:ℝ)/2) • Measure.dirac (spot false)+
  ENNReal.ofReal ((p:ℝ)/2) • Measure.dirac (spot b)
instance (p : unitInterval) (b : Bool) : IsProbabilityMeasure (testLaw p b) where
  measure_univ := by
    simp only [testLaw,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
    have ha := sub_nonneg.mpr p.2.2
    have hb : 0≤(p:ℝ)/2 := by linarith only [p.2.1]
    rw [← ENNReal.ofReal_add ha hb,← ENNReal.ofReal_add (add_nonneg ha hb) hb]
    convert ENNReal.ofReal_one using 2;ring

theorem law_integral (p : unitInterval) (b : Bool) (f : Obs → ℝ) :
    ∫ z,f z ∂testLaw p b=(1-(p:ℝ))*f base+((p:ℝ)/2)*f (spot false)+((p:ℝ)/2)*f (spot b) := by
  have hi (a : ℝ) (z : Obs) : Integrable f (ENNReal.ofReal a • Measure.dirac z) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [testLaw,integral_add_measure ((hi ..).add_measure (hi ..)) (hi ..),integral_add_measure (hi ..) (hi ..)]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2),
    ENNReal.toReal_ofReal (show 0≤(p:ℝ)/2 by linarith only [p.2.1]),smul_eq_mul]

noncomputable def target (b : Bool) : State := if b then ⟨3/5,by norm_num [I]⟩ else start
noncomputable def coef (b : Bool) : ℝ := if b then 5/16 else 1/8

theorem exact_gap (p : unitInterval) (b : Bool) (w : ℝ) :
    excessRisk I (testLaw p b) loss w=(p:ℝ)*coef b*(w-target b)^2 := by
  let F := populationRisk (testLaw p b) loss
  have he (w : ℝ) : F w-F (target b)=(p:ℝ)*coef b*(w-target b)^2 := by
    dsimp only [F,populationRisk]
    rw [law_integral,law_integral]
    cases b <;> norm_num [target,base,spot,coef,loss,start,zero,half] <;> ring
  have hmin : IsMinOn F I (target b) := by
    apply isMinOn_iff.mpr;intro u _
    have hc : 0≤coef b := by cases b <;> norm_num [coef]
    linarith only [he u,mul_nonneg (mul_nonneg p.2.1 hc) (sq_nonneg (u-target b))]
  rw [excessRisk,optimalRisk_eq_of_min (target b).2 hmin]
  exact he w

theorem paired_gap (p : unitInterval) (w : State) :
    (p:ℝ)/100≤excessRisk I (testLaw p false) loss w+excessRisk I (testLaw p true) loss w := by
  rw [exact_gap,exact_gap]
  norm_num only [coef,target,start,Bool.false_eq_true,↓reduceIte,ite_true]
  nlinarith only [mul_nonneg p.2.1 (sq_nonneg ((w:ℝ)-4/5)),mul_nonneg p.2.1 (sq_nonneg ((w:ℝ)-3/5))]

theorem base_law (p : unitInterval) (b : Bool) : (testLaw p b).real {base}=1-p := by
  have hne (a : Bool) : spot a≠base := by cases a <;> simp [spot,base,start,zero,half]
  simp [testLaw,measureReal_def,Measure.dirac_apply' _ (measurableSet_singleton _),hne,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]

noncomputable def mass (n : ℕ) (hn : 0<n) : unitInterval :=
  ⟨1/(2*n),by constructor
              · positivity
              · apply (div_le_iff₀ (by positivity)).mpr
                have h : (1:ℝ)≤n := by exact_mod_cast hn
                linarith⟩
theorem base_sample {n : ℕ} (hn : 0<n) (b : Bool) :
    1/2≤(Chain.law (testLaw (mass n hn) b) n).real {fun _ ↦ base} := by
  let p := mass n hn
  have hid : (Chain.law (testLaw p b) n).real {fun _ ↦ base}=(1-(p:ℝ))^n := by
    simp only [Chain.law,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
    change (∏ _ : Fin n,(testLaw p b).real {base})=_
    simp [base_law]
  change 1/2≤(Chain.law (testLaw p b) n).real {fun _ ↦ base}
  rw [hid]
  have h := one_add_mul_le_pow (a := -(p:ℝ)) (by linarith only [p.2.2]) n
  rw [← sub_eq_add_neg] at h
  have hx : (n:ℝ)*(p:ℝ)=1/2 := by dsimp [p,mass];field_simp
  linarith only [h,hx]

end LastIterate.Regression.Statistical

