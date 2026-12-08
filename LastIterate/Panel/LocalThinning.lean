module

public import LastIterate.FreshSample
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.UniformOn
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Independent thinning of uniformly sampled candidate lags -/
public section
namespace LastIterate.Panel

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

variable {r : ℕ} {E : Type*} [MeasurableSpace E]

/-- Number of failed tests, written as a real sum of indicators. -/
@[expose] noncomputable def violationSum (A : Fin r → Set E) (z : Fin r → E) : ℝ :=
  ∑ i, (A i).indicator (fun _ ↦ (1:ℝ)) (z i)

/-- Chernoff thinning on the original product of independent lag laws.
The exponent is linear in `γ r`, even for a small acceptance fraction. -/
theorem independent_thinning_tail (μ : Fin r → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Fin r → Set E) (hA : ∀ i, MeasurableSet (A i)) {γ : ℝ}
    (hb : ∀ i, (μ i).real (A i) ≤ γ/8) :
    (Measure.pi μ).real {z | γ*r ≤ violationSum A z} ≤ Real.exp (-(3/4:ℝ)*γ*r) := by
  classical
  let f (i : Fin r) (x : E) := (A i).indicator (fun _ ↦ (1:ℝ)) x
  let g (i : Fin r) (x : E) := 1 + (Real.exp 1 - 1) * f i x
  have hm (i) : Measurable (f i) := measurable_const.indicator (hA i)
  have hi (i) : Integrable (f i) (μ i) := (integrable_const _).indicator (hA i)
  have heg (i) (x : E) : Real.exp (f i x) = g i x := by
    by_cases hx : x ∈ A i <;> simp [g,f,hx]
  have he (z : Fin r → E) : Real.exp (violationSum A z) = ∏ i, g i (z i) := by
    change Real.exp (∑ i, f i (z i)) = _
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ heg i _
  have hg (i : Fin r) : (∫ x, g i x ∂μ i) ≤ Real.exp (γ/4) := by
    dsimp only [g]
    rw [integral_add (integrable_const _) ((hi i).const_mul _),integral_const_mul]
    have hf : ∫ x, f i x ∂μ i = (μ i).real (A i) := by simp [f,integral_indicator_const _ (hA i)]
    rw [hf]; simp only [integral_const,probReal_univ,one_smul]
    apply le_trans _ (Real.add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three] : Real.exp 1-1 ≤ 2)
      (measureReal_nonneg (μ := μ i) (s := A i))
    linarith only [h,hb i]
  have hmg : (∫ z, Real.exp (violationSum A z) ∂Measure.pi μ) ≤ Real.exp ((γ/4)*r) := by
    simp_rw [he]
    rw [integral_fintype_prod_eq_prod]
    calc
      _ ≤ ∏ _i : Fin r, Real.exp (γ/4) := Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun x ↦ (heg i x ▸ (Real.exp_pos _).le)) (fun i _ ↦ hg i)
      _ = _ := by simp [mul_comm,Real.exp_nat_mul]
  have hmV : Measurable (violationSum A) := Finset.measurable_fun_sum _ (fun i _ ↦ (hm i).comp (measurable_pi_apply i))
  have hIV : Integrable (fun z ↦ Real.exp (violationSum A z)) (Measure.pi μ) := by
    apply Integrable.mono' (integrable_const (Real.exp r)) (Real.continuous_exp.measurable.comp hmV).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    change ‖Real.exp (violationSum A z)‖ ≤ Real.exp r
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      violationSum A z ≤ ∑ _i : Fin r, (1:ℝ) := Finset.sum_le_sum (fun i _ ↦ by by_cases hh : z i ∈ A i <;> simp [hh])
      _ = _ := by simp
  have hmark := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun z ↦ (Real.exp_pos (violationSum A z)).le)
    hIV (Real.exp (γ*r))).trans hmg
  have hset : {z | Real.exp (γ*r) ≤ Real.exp (violationSum A z)} = {z | γ*r ≤ violationSum A z} := by ext; simp
  rw [hset] at hmark
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (γ*r))).mp
  rw [← Real.exp_add]
  convert hmark using 1; congr 1; ring

/-- Suppose the learner's entire trajectory is known in `m` and the
auxiliary draws have their independent product law given that history.
The density of bad candidates need only be small on the trajectory event
`G`. We bound the joint event, never condition the draws on acceptance. -/
theorem condExp_independent_thinning {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (μ : Fin r → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {K : Ω → Fin r → E} (hmK : Measurable[mΩ] K) (hi : Indep m (MeasurableSpace.comap K inferInstance) P)
    (hK : P.map K = Measure.pi μ) (A : Fin r → Ω → Set E)
    (hA : ∀ i, MeasurableSet[m.prod inferInstance] {p : Ω × E | p.2 ∈ A i p.1})
    {G : Set Ω} (hG : MeasurableSet[m] G) {γ : ℝ}
    (hb : ∀ ω ∈ G, ∀ i, (μ i).real (A i ω) ≤ γ/8) :
    let F := {ω | ω∈G ∧ γ*r ≤ violationSum (fun i ↦ A i ω) (K ω)}
    MeasurableSet[m ⊔ MeasurableSpace.comap K inferInstance] F ∧
      P[F.indicator (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P] fun _ ↦ Real.exp (-(3/4:ℝ)*γ*r) := by
  classical
  intro F₀
  let D := {p : Ω × (Fin r → E) | p.1∈G ∧ γ*r ≤ violationSum (fun i ↦ A i p.1) p.2}
  have hD : MeasurableSet[m.prod inferInstance] D := by
    change MeasurableSet[m.prod inferInstance] ((Prod.fst ⁻¹' G) ∩ {p : Ω × (Fin r → E) | γ*r ≤ violationSum (fun i ↦ A i p.1) p.2})
    apply (measurable_fst hG).inter
    apply measurableSet_le measurable_const
    apply Finset.measurable_fun_sum
    intro i _
    let M : Set (Ω × (Fin r → E)) := {p | p.2 i ∈ A i p.1}
    have hM : MeasurableSet[m.prod inferInstance] M := by
      let f (p : Ω × (Fin r → E)) := (p.1,p.2 i)
      have hf : @Measurable _ _ (m.prod inferInstance) (m.prod inferInstance) f :=
        measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
      exact hf (hA i)
    have he : (fun p : Ω × (Fin r → E) ↦ (A i p.1).indicator (fun _ ↦ (1:ℝ)) (p.2 i)) = M.indicator (fun _ ↦ 1) := by
      funext p; by_cases h : p.2 i ∈ A i p.1 <;> simp [M,h]
    rw [he]; exact measurable_const.indicator hM
  let B := {ω | (ω,K ω) ∈ D}
  constructor
  · apply Measurable.prodMk _ _ hD
    · exact @measurable_id Ω m |>.mono le_sup_left le_rfl
    · exact Measurable.of_comap_le le_sup_right
  have hB : MeasurableSet[mΩ] B := ((measurable_id.mono hm le_rfl).prodMk hmK) hD
  let F := D.indicator (fun _ ↦ (1:ℝ))
  have hF : Measurable[m.prod inferInstance] F := measurable_const.indicator hD
  have he : (fun ω ↦ F (ω,K ω)) = B.indicator (fun _ ↦ 1) := by
    funext ω; by_cases hh : (ω,K ω)∈D <;> simp [F,B,hh]
  have hint : Integrable (fun ω ↦ F (ω,K ω)) P := he ▸ (integrable_const _).indicator hB
  have h := condExp_fresh_sample hm hmK hi hK hF hint
  rw [he] at h
  change P[B.indicator (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P] _
  refine h.le.trans (.of_forall fun ω ↦ ?_)
  change (∫ z, F (ω,z) ∂Measure.pi μ) ≤ Real.exp (-(3/4:ℝ)*γ*r)
  by_cases hω : ω ∈ G
  · let Dω := {z : Fin r → E | γ*r ≤ violationSum (fun i ↦ A i ω) z}
    have hAω i : MeasurableSet (A i ω) := measurable_prodMk_left (hA i)
    have hmDω : MeasurableSet Dω := measurableSet_le measurable_const (Finset.measurable_fun_sum _
      (fun i _ ↦ (measurable_const.indicator (hAω i)).comp (measurable_pi_apply i)))
    have hf : (fun z ↦ F (ω,z)) = Dω.indicator (fun _ ↦ 1) := by
      funext z; by_cases hh : γ*r ≤ violationSum (fun i ↦ A i ω) z <;> simp [F,D,Dω,hω,hh]
    rw [hf,integral_indicator_const _ hmDω]
    simpa using independent_thinning_tail μ (fun i ↦ A i ω) hAω (hb ω hω)
  · have hf : (fun z ↦ F (ω,z)) = fun _ ↦ 0 := by funext z; simp [F,D,hω]
    rw [hf,integral_zero]; exact (Real.exp_pos _).le

/-- The interval `[t,2t)` is half of the suffix of length `2t`. A common
floor and one average bound therefore suffice for the stated `γ/8`
upper fraction under an actual uniform integer lag, path by path. -/
theorem uniform_half_suffix_bad {t : ℕ} (ht : 0 < t) (R : ℕ → ℝ) {b δ γ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hfloor : ∀ j ∈ Finset.Icc 1 (2*t), b-δ ≤ R j)
    (havg : ∑ j ∈ Finset.Icc 1 (2*t), R j ≤ (2*t:ℕ)*(b+δ)) :
    (uniformOn (Finset.Ico t (2*t) : Set ℕ)).real
      (↑((Finset.Ico t (2*t)).filter fun j ↦ b + 32*δ/γ < R j) : Set ℕ) ≤ γ/8 := by
  classical
  let I := Finset.Icc 1 (2*t)
  let D := Finset.Ico t (2*t)
  let B := D.filter fun j ↦ b + 32*δ/γ < R j
  let f (j : ℕ) := R j - (b-δ)
  have hI : I.card = 2*t := by simp [I]
  have hD : D.card = t := by simp [D]; omega
  have hBD : B ⊆ D := Finset.filter_subset ..
  have hsubset : D ⊆ I := by
    intro j hj
    have h := Finset.mem_Ico.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,h.2.le⟩
  have hmass : ∑ j ∈ I, f j ≤ 4*(t:ℝ)*δ := by
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,hI,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    change ∑ j ∈ I, R j ≤ (2*t:ℕ)*(b+δ) at havg
    push_cast at havg
    linarith only [havg]
  have hc : (B.card:ℝ)*(32*δ/γ) ≤ 4*(t:ℝ)*δ := by
    calc
      _ = ∑ _j ∈ B, (32*δ/γ) := by simp
      _ ≤ ∑ j ∈ B, f j := Finset.sum_le_sum fun j hj ↦ by
        have hh := (Finset.mem_filter.mp hj).2
        dsimp [f]; linarith
      _ ≤ ∑ j ∈ I, f j := Finset.sum_le_sum_of_subset_of_nonneg (hBD.trans hsubset) (fun j hj _ ↦ sub_nonneg.mpr (hfloor j hj))
      _ ≤ _ := hmass
  change (uniformOn (D : Set ℕ)).real (B : Set ℕ) ≤ _
  rw [measureReal_def,uniformOn_apply_finset,Finset.inter_eq_right.mpr hBD,hD,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  apply (div_le_iff₀ ht').mpr
  have hh := (div_le_iff₀ hγ).mp (show (B.card:ℝ)* (32*δ) / γ ≤ 4*t*δ from by simpa [mul_div_assoc] using hc)
  apply (mul_le_mul_iff_of_pos_right hδ).mp
  linarith only [hh]

end LastIterate.Panel
