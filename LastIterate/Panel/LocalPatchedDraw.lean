module

public import LastIterate.Panel.LocalStopped
public import LastIterate.Cross.ProductRun

/-! # Completing a draw of prescribed conditional law by unused auxiliary randomness -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω Y : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mY : MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : Measure Y) [IsProbabilityMeasure ν]

@[expose] noncomputable def patchedDraw (I : Set Ω) (a : Ω → Y) (p : Ω × Y) : Y := by
  classical
  exact if p.1∈I then a p.1 else p.2

/-- The input is exactly the sampling law on the indicated cell of the
observable history. Use the given draw inside it; use a new independent
sample off the cell. The patched draw is then genuinely independent of
the entire observable field and has the specified fixed law globally. -/
theorem patchedDraw_data (hm : m≤mΩ) {I : Set Ω} (hI : MeasurableSet[m] I)
    {a : Ω → Y} (ha : Measurable a)
    (h : ∀ E,MeasurableSet[m] E → E⊆I → ∀ F,MeasurableSet F → P (E∩a ⁻¹' F)=P E*ν F) :
    Measurable (patchedDraw I a) ∧ (P.prod ν).map (patchedDraw I a) = ν ∧
      Indep (m.comap (Prod.fst : Ω × Y → Ω)) (mY.comap (patchedDraw I a)) (P.prod ν) := by
  classical
  let A := patchedDraw I a
  have hI' := hm _ hI
  have hAm : Measurable A := (ha.comp measurable_fst).ite (measurable_fst hI') measurable_snd
  have factor (E) (hE:MeasurableSet[m] E) (F) (hF:MeasurableSet F) :
      (P.prod ν) ((Prod.fst ⁻¹' E) ∩ A ⁻¹' F) = P E*ν F := by
    have he : (Prod.fst ⁻¹' E) ∩ A ⁻¹' F =
        ((E∩I∩a ⁻¹' F) ×ˢ Set.univ) ∪ ((E\I) ×ˢ F) := by
      ext ⟨ω,y⟩; by_cases hh : ω∈I <;> simp [A,patchedDraw,hh]
    have hdis : Disjoint ((E∩I∩a ⁻¹' F) ×ˢ (Set.univ : Set Y)) ((E\I) ×ˢ F) := by
      apply Set.disjoint_left.mpr
      exact fun _ h₁ h₂ ↦ h₂.1.2 h₁.1.1.2
    rw [he,measure_union hdis (((hm _ hE).diff hI').prod hF),Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,
      h (E∩I) (hE.inter hI) inter_subset_right F hF,← add_mul,measure_inter_add_sdiff _ hI']
  have hL : (P.prod ν).map A=ν := by
    ext F hF
    rw [Measure.map_apply hAm hF]
    simpa using factor Set.univ (@MeasurableSet.univ Ω m) F hF
  refine ⟨hAm,hL,(Indep_iff ..).mpr ?_⟩
  rintro _ _ ⟨E,hE,rfl⟩ ⟨F,hF,rfl⟩
  rw [factor E hE F hF,← Measure.map_apply hAm hF,hL]
  congr 1
  exact (measurePreserving_fst (μ:=P) (ν:=ν)).measure_preimage ((hm _ hE).nullMeasurableSet) |>.symm

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Conditional expectation commutes with pullback to the pulled-back
history. No right inverse, disintegration, or standard Borel condition. -/
theorem pullback_condExp {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) (hm : m≤mΩ)
    {f : Ω → ℝ} (hf : Integrable f P) :
    (P[f|m] ∘ φ) =ᵐ[P'] P'[f ∘ φ | m.comap φ] := by
  have hh : m.comap φ ≤ mΩ' := (MeasurableSpace.comap_mono hm).trans hφ.measurable.comap_le
  have hce : Integrable (P[f|m]) P := integrable_condExp
  have hf' := (hφ.integrable_comp hf.aestronglyMeasurable).mpr hf
  apply ae_eq_condExp_of_forall_setIntegral_eq hh hf'
  · intro S _ _;exact ((hφ.integrable_comp hce.aestronglyMeasurable).mpr hce).integrableOn
  · rintro _ ⟨S,hS,rfl⟩ _
    have h₁ := setIntegral_map (μ:=P') (g:=φ) (hm _ hS) (hφ.map_eq ▸ hce.aestronglyMeasurable) hφ.measurable.aemeasurable
    have h₂ := setIntegral_map (μ:=P') (g:=φ) (hm _ hS) (hφ.map_eq ▸ hf.aestronglyMeasurable) hφ.measurable.aemeasurable
    rw [hφ.map_eq,setIntegral_condExp hm hf hS] at h₁
    rw [hφ.map_eq] at h₂
    exact h₁.symm.trans h₂
  · exact (stronglyMeasurable_condExp.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
theorem fst_ae_iff {p : Ω → Prop} :
    (∀ᵐ z : Ω × Y ∂P.prod ν,p z.1) ↔ ∀ᵐ ω ∂P,p ω := by
  constructor
  · intro h
    filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
    exact eventually_const.mp hω
  · exact (measurePreserving_fst (μ:=P) (ν:=ν)).quasiMeasurePreserving.ae

theorem fst_condSmall_iff (hm : m≤mΩ) (B : Set Ω) (hB : MeasurableSet B) (b:ℝ) :
    CondSmall (P.prod ν) (m.comap Prod.fst) (Prod.fst ⁻¹' B) b ↔ CondSmall P m B b := by
  let X := B.indicator (fun _ ↦ (1:ℝ))
  have hh := pullback_condExp (measurePreserving_fst (μ:=P) (ν:=ν)) hm (f:=X) ((integrable_const _).indicator hB)
  have he : X ∘ (Prod.fst : Ω × Y → Ω) = (Prod.fst ⁻¹' B).indicator (fun _ ↦ (1:ℝ)) := by
    funext z;by_cases hx:z.1∈B <;> simp [X,hx]
  rw [he] at hh
  change _ ↔ ∀ᵐ ω ∂P,P[X|m] ω ≤ b
  rw [← fst_ae_iff ν]
  exact eventually_congr (hh.mono fun z hz ↦ by simp only [Function.comp_apply] at hz;rw [hz])

end LastIterate.Panel
