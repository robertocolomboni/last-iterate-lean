module

public import LastIterate.FreshSample

/-! # Conditional exceptional-set calculus for auxiliary lag sampling -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

@[expose] noncomputable def CondSmall (P : Measure Ω) (m : MeasurableSpace Ω) (B : Set Ω) (b : ℝ) :=
  P[B.indicator (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P] fun _ ↦ b

theorem CondSmall.tower (h₀ : m₀≤m) (hm : m≤mΩ) {B : Set Ω} {b : ℝ}
    (h : CondSmall P m B b) : CondSmall P m₀ B b := by
  have hh := condExp_mono (m := m₀) integrable_condExp (integrable_const b) h
  rw [condExp_const (h₀.trans hm)] at hh
  exact (condExp_condExp_of_le (μ := P) h₀ hm).symm.le.trans hh

theorem CondSmall.of_subset {A B : Set Ω} {b : ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hs : A ⊆ B) (h : CondSmall P m B b) : CondSmall P m A b := by
  apply Filter.EventuallyLE.trans (condExp_mono (m:=m) ((integrable_const _).indicator ha) ((integrable_const _).indicator hb) _) h
  exact .of_forall fun ω ↦ by
    by_cases hω : ω∈A
    · simp [hω,hs hω]
    · simp [hω,Set.indicator_nonneg (fun _ _ ↦ zero_le_one)]

theorem CondSmall.union {A B : Set Ω} {a b : ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h₁ : CondSmall P m A a) (h₂ : CondSmall P m B b) : CondSmall P m (A∪B) (a+b) := by
  let X := A.indicator (fun _ ↦ (1:ℝ))
  let Y := B.indicator (fun _ ↦ (1:ℝ))
  have hi : Integrable X P := (integrable_const _).indicator ha
  have hj : Integrable Y P := (integrable_const _).indicator hb
  have hmaj : (A∪B).indicator (fun _ ↦ (1:ℝ)) ≤ᵐ[P] X+Y := .of_forall fun ω ↦ by
    by_cases hω : ω∈A <;> by_cases hω' : ω∈B <;> simp [X,Y,hω,hω']
  have hh := condExp_mono (m:=m) ((integrable_const _).indicator (ha.union hb)) (hi.add hj) hmaj
  filter_upwards [hh,condExp_add hi hj m,h₁,h₂] with ω h₃ h₄ h₅ h₆
  exact h₃.trans (h₄.le.trans (add_le_add h₅ h₆))

theorem CondSmall.finUnion {ι : Type*} (T : Finset ι) (B : ι → Set Ω) (b : ι → ℝ)
    (hB : ∀ i∈T, MeasurableSet (B i)) (h : ∀ i∈T, CondSmall P m (B i) (b i)) :
    CondSmall P m (⋃ i∈T, B i) (∑ i∈T,b i) := by
  classical
  let X (i : ι) := (B i).indicator (fun _ ↦ (1:ℝ))
  have hX (i) (hi:i∈T) : Integrable (X i) P := (integrable_const _).indicator (hB i hi)
  let D := ⋃ i∈T, B i
  have hD : MeasurableSet D := T.measurableSet_biUnion hB
  have hmaj : D.indicator (fun _ ↦ (1:ℝ)) ≤ᵐ[P] ∑ i∈T,X i := .of_forall fun ω ↦ by
    rw [Finset.sum_apply]
    by_cases hh : ω ∈ D
    · obtain ⟨i,hi,hw⟩ : ∃ i∈T,ω∈B i := by simpa [D] using hh
      simpa [X,hh,hw] using Finset.single_le_sum (s := T) (f := fun i ↦ X i ω)
        (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hi
    · simpa [hh] using Finset.sum_nonneg (s:=T) (f:=fun i ↦ X i ω)
        (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hm := condExp_mono (m:=m) ((integrable_const _).indicator hD) (integrable_finsetSum' T hX) hmaj
  have ha : ∀ᵐ ω ∂P, ∀ i∈T,P[X i|m] ω ≤ b i := (T.eventually_all).mpr h
  filter_upwards [hm,condExp_finsetSum (μ:=P) hX m,ha] with ω h₁ h₂ h₃
  rw [h₂,Finset.sum_apply] at h₁
  exact h₁.trans (Finset.sum_le_sum h₃)

/-- Choose an index independently of the *whole* trajectory. The
original history-conditional bound for a fixed index also bounds the
chosen bad event, with no factor for the number of possible index values. -/
theorem condSmall_independent_choice {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (h₀ : m₀≤m) (hm : m≤mΩ) (T : Finset ι) (B : ι → Set Ω)
    (hB : ∀ i∈T, MeasurableSet[m] (B i)) {b : ℝ} (hb : 0≤b)
    (h : ∀ i∈T, CondSmall P m₀ (B i) b) {K : Ω → ι} (hK : Measurable K)
    (hi : Indep m (MeasurableSpace.comap K inferInstance) P) :
    CondSmall P m₀ (⋃ i∈T, B i ∩ K ⁻¹' {i}) b := by
  classical
  let ν := P.map K
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hK.aemeasurable).mpr inferInstance
  let w (i : ι) := ν.real {i}
  let C (i : ι) := B i ∩ K ⁻¹' {i}
  have hc (i) (hit : i∈T) : MeasurableSet (C i) := (hm _ (hB i hit)).inter (hK (measurableSet_singleton i))
  have hterm (i) (hit : i∈T) : CondSmall P m₀ (C i) (w i*b) := by
    let X := (B i).indicator (fun _ ↦ (1:ℝ))
    let F (p : Ω × ι) := X p.1 * ({i}:Set ι).indicator (fun _ ↦ (1:ℝ)) p.2
    have hF : Measurable[m.prod inferInstance] F := ((measurable_const.indicator (hB i hit)).comp measurable_fst).mul
      ((measurable_const.indicator (measurableSet_singleton i)).comp measurable_snd)
    have he : (fun ω ↦ F (ω,K ω)) = (C i).indicator (fun _ ↦ (1:ℝ)) := by
      funext ω; by_cases hh : ω∈B i <;> by_cases hk : K ω=i <;> simp [F,X,C,hh,hk]
    have hh := condExp_fresh_sample (μ:=ν) hm hK hi rfl hF
      (he ▸ (integrable_const _).indicator (hc i hit))
    rw [he] at hh
    have hsec : P[(C i).indicator (fun _ ↦ (1:ℝ))|m] =ᵐ[P] w i • X := hh.trans (.of_forall fun ω ↦ by
      change (∫ v, X ω * ({i}:Set ι).indicator (fun _ ↦ (1:ℝ)) v ∂ν) = w i * X ω
      rw [integral_const_mul,integral_indicator_const _ (measurableSet_singleton i)]
      simp [w,mul_comm])
    have had := (condExp_condExp_of_le (μ:=P) (f := (C i).indicator (fun _ ↦ (1:ℝ))) h₀ hm).symm.trans
      ((condExp_congr_ae (m:=m₀) hsec).trans (condExp_smul (μ:=P) (w i) X m₀))
    filter_upwards [had,h i hit] with ω h₁ h₂
    exact h₁.le.trans (mul_le_mul_of_nonneg_left h₂ measureReal_nonneg)
  have hall := CondSmall.finUnion T C (fun i ↦ w i*b) hc hterm
  have hwt : (∑ i∈T, w i) ≤ 1 := by
    simp only [w,sum_measureReal_singleton]
    simp
  exact hall.trans (.of_forall fun _ ↦ by
    rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right hwt hb)

end LastIterate.Panel
