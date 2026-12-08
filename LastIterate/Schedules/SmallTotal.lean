module
public import LastIterate.Schedules.Seed
import all LastIterate.Schedules.Seed
import all LastIterate.Lower.AffineTesting
/-! The small-total-step alternative (4247–4252). The adverse endpoint
is selected from a single conditional expectation over all inactive seeds,
not separately for each seed. -/
public section
namespace LastIterate.Schedules.Prescription
open Set MeasureTheory AffineTesting
variable {U : Type*} [MeasurableSpace U] (p : Prescription U) (ν : Measure U) [IsProbabilityMeasure ν]

theorem far_endpoint (n : ℕ) (T : Set U) :
    ∃ b : Bool, ν.real T/2 ≤ ∫ u in T,p.meanSide n b fair u ∂ν := by
  have hI : Integrable (p.meanSide n true fair) (ν.restrict T) :=
    unit_integrable (p.mean_meas ..) (p.mean_mem n true fair)
  by_cases h : ν.real T/2 ≤ ∫ u in T,p.meanSide n true fair u ∂ν
  · exact ⟨true,h⟩
  · refine ⟨false,?_⟩
    simp_rw [mean_flip]
    rw [integral_sub (integrable_const _) hI,setIntegral_const,smul_eq_mul,mul_one]
    linarith

noncomputable abbrev good (p : Prescription U) (n : ℕ) (b : Bool) :=
  {y : U × (Fin n → Bool) | 1/8 ≤ side b (p.output n y)}

theorem small_total (n : ℕ) (s : ℝ) (r : Bias) (hr : 0≤r.val) (hrs : r.val*s≤1/4)
    (hE : ν.real (active p.γ n s)<1/2) :
    ∃ b : Bool,
      ν.real (p.smallSeeds n s)/4 ≤ ∫ u in p.smallSeeds n s,p.meanSide n b (orient b r) u ∂ν ∧
      ν.real (p.smallSeeds n s)/7 ≤ (ν.prod (iid (orient b r) n)).real (p.good n b) ∧
      1/14 ≤ (ν.prod (iid (orient b r) n)).real (p.good n b) := by
  classical
  let T := p.smallSeeds n s
  have hT : MeasurableSet T := (p.active_meas n s).compl
  have ht : 1/2 ≤ ν.real T := by
    change 1/2 ≤ ν.real (active p.γ n s)ᶜ
    rw [measureReal_compl (p.active_meas n s),probReal_univ]; linarith
  obtain ⟨b,hb⟩ := p.far_endpoint ν n T
  let q := orient b r
  let m := p.meanSide n b q
  let f := p.meanSide n b fair
  let P := iid q n
  let A := p.good n b
  have hA : MeasurableSet A := measurableSet_le measurable_const ((side_meas b).comp (p.output_meas n))
  let π (u : U) := P.real (Prod.mk u ⁻¹' A)
  have hπ : Measurable π := (measurable_measure_prodMk_left (ν:=P) hA).ennreal_toReal
  have hI (r' : Bias) : Integrable (p.meanSide n b r') (ν.restrict T) :=
    unit_integrable (p.mean_meas ..) (p.mean_mem n b r')
  have hπI : Integrable π ν := unit_integrable hπ (fun _ ↦ ⟨measureReal_nonneg,
    (measureReal_mono (μ:=P) (subset_univ _)).trans_eq probReal_univ⟩)
  have hc : ∫ u in T, f u-m u ∂ν ≤ ∫ _u in T,(1/4:ℝ) ∂ν := by
    apply setIntegral_mono_on ((hI fair).sub (hI q)) (integrable_const _) hT
    exact fun u hu ↦ (p.mean_cost n b r hr hu).trans hrs
  rw [integral_sub (hI fair) (hI q),setIntegral_const,smul_eq_mul] at hc
  have hm : ν.real T/4 ≤ ∫ u in T,m u ∂ν := by change _ ≤ ∫ u in T,f u ∂ν at hb; linarith
  have hprob (u : U) : m u ≤ 1/8+(1-1/8)*π u :=
    mean_probability P Integrable.of_finite (measurable_of_finite _)
      (fun z ↦ (side_mem b (p.output_mem (u,z))).2) (by norm_num)
  have hi := integral_mono (hI q) ((integrable_const (1/8:ℝ)).add
    (hπI.integrableOn.const_mul (1-1/8))) hprob
  change (∫ u in T,m u ∂ν) ≤ ∫ u in T,1/8+(1-1/8)*π u ∂ν at hi
  rw [integral_add (integrable_const _) (hπI.integrableOn.const_mul _),setIntegral_const,
    smul_eq_mul,integral_const_mul] at hi
  have hp : ν.real T/7 ≤ ∫ u in T,π u ∂ν := by linarith only [hm,hi]
  have hh : (∫ u in T,π u ∂ν) ≤ ∫ u,π u ∂ν :=
    setIntegral_le_integral hπI (ae_of_all _ fun _ ↦ measureReal_nonneg)
  have hj := product_sections ν P A hA
  change (ν.prod P).real A = ∫ u,π u ∂ν at hj
  have hfull := hp.trans (hh.trans_eq hj.symm)
  exact ⟨b,hm,hfull,(by linarith only [ht] : 1/14 ≤ ν.real T/7).trans hfull⟩

theorem small_total_excess (n : ℕ) {s : ℝ} (hs : 1≤s) (hE : ν.real (active p.γ n s)<1/2) :
    ∃ q : Bias, |q.val|=1/(4*s) ∧
      1/14 ≤ (ν.prod (iid q n)).real {y | 1/(32*s) ≤
        excessRisk (Icc 0 1) (signLaw q) (sampleLoss 1) (p.output n y)} := by
  have hs' : 0<s := lt_of_lt_of_le zero_lt_one hs
  let r : Bias := ⟨1/(4*s),⟨by linarith [show 0 < 1/(4*s) by positivity],
    (div_le_one (by positivity)).mpr (by linarith)⟩⟩
  have hr : 0<r.val := by change 0<1/(4*s); positivity
  have he : r.val*s = 1/4 := by change 1/(4*s)*s=1/4; field_simp
  obtain ⟨b,_,_,hb⟩ := p.small_total ν n s r hr.le he.le hE
  refine ⟨orient b r,?_,hb.trans (measureReal_mono ?_)⟩
  · cases b <;> simp [orient,AffineTesting.flip,r,hs'.le]
  · intro y hy
    change 1/8≤side b (p.output n y) at hy
    change 1/(32*s) ≤ excessRisk _ _ _ _
    rw [excess_eq zero_le_one zero_le_one]
    have hval : r.val*(1/8) = 1/(32*s) := by change 1/(4*s)*(1/8)=1/(32*s); field_simp; ring
    rw [← hval]
    cases b
    · simpa only [side,orient,Bool.false_eq_true,↓reduceIte,AffineTesting.flip,neg_nonneg,not_le.mpr hr,neg_neg,one_mul]
        using mul_le_mul_of_nonneg_left hy hr.le
    · simpa only [side,orient,↓reduceIte,hr.le,one_mul] using mul_le_mul_of_nonneg_left hy hr.le
end LastIterate.Schedules.Prescription
