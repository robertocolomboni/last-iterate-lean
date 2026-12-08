module
public import LastIterate.OraclePanel.FixedSpec
public import Mathlib.Probability.ConditionalProbability
/-! Localization to a non-null event known beforehand. In contrast to a
collection of unconditional tail bounds, this transport loses no factor
for the number of possible prescriptions. -/
@[expose] public section
namespace LastIterate.OraclePanel
open MeasureTheory ProbabilityTheory Set Filter Panel
open scoped ProbabilityTheory ENNReal
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {I B : Set Ω}

theorem cell_ae (hI : MeasurableSet I) {p : Ω → Prop} :
    (∀ᵐ ω ∂P[|I],p ω) ↔ ∀ᵐ ω ∂P,ω∈I → p ω := by
  rw [ProbabilityTheory.cond,Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top P I)),ae_restrict_iff' hI]

theorem cell_condExp (hm : m≤mΩ) (hI : MeasurableSet[m] I) (hpos : P I≠0)
    {f : Ω → ℝ} (hi : Integrable f P) :
    (P[|I])[f|m] =ᵐ[P[|I]] P[f|m] := by
  let : IsProbabilityMeasure P[|I] := cond_isProbabilityMeasure hpos
  have hc : (P I)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr hpos
  have ht : Integrable f P[|I] := hi.restrict.smul_measure hc
  have hg : Integrable (P[f|m]) P[|I] := integrable_condExp.restrict.smul_measure hc
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm ht (fun _ _ _ ↦ hg.integrableOn) _ stronglyMeasurable_condExp.aestronglyMeasurable
  intro E hE _
  simp only [ProbabilityTheory.cond,Measure.restrict_smul,integral_smul_measure,Measure.restrict_restrict (hm _ hE)]
  rw [setIntegral_condExp hm hi (hE.inter hI)]

theorem cell_small (hm : m≤mΩ) (hI : MeasurableSet[m] I) (hpos : P I≠0) (hB : MeasurableSet B)
    {b : ℝ} (hb : 0≤b) (h : CondSmall P[|I] m B b) : CondSmall P m (I∩B) b := by
  classical
  let f := B.indicator (fun _ ↦ (1:ℝ))
  have hi : Integrable f P := (integrable_const _).indicator hB
  have hx := cell_condExp hm hI hpos hi
  have hh := (cell_ae (hm _ hI)).mp (hx.symm.le.trans h)
  have he : (I∩B).indicator (fun _ ↦ (1:ℝ))=I.indicator f := by simp only [f,indicator_indicator]
  unfold CondSmall;rw [he]
  filter_upwards [hh,condExp_indicator hi hI] with ω hw hω
  rw [hω];by_cases hmem : ω∈I
  · simpa [hmem] using hw hmem
  · simpa [hmem] using hb

theorem cell_row {Q r t : ℕ} {a : Ω → Fin r → ℕ} {T : Ω → ℕ} (hm : m≤mΩ)
    (hI : MeasurableSet[m] I) (hpos : P I≠0) (ha : Measurable a)
    (hrow : ConditionalPanelRow P m Q r T a) (hT : ∀ ω∈I,T ω=t) (hQ : 0<Q) (ht : 0<t) :
    (P[|I]).map a=Cross.rowLaw Q r t ∧ Indep m (MeasurableSpace.comap a inferInstance) P[|I] := by
  have hcell := hrow.on_cell hm ha hT hQ ht
  have hp := hm _ hI
  have hf (E) (hE:MeasurableSet[m] E) (F) (hF:MeasurableSet F) :
      P[E∩a ⁻¹' F|I] = P[E|I]*Cross.rowLaw Q r t F := by
    rw [cond_apply hp,cond_apply hp,← inter_assoc,hcell (I∩E) (hI.inter hE) inter_subset_left F hF,mul_assoc]
  have hL : (P[|I]).map a=Cross.rowLaw Q r t := by
    let : IsProbabilityMeasure P[|I] := cond_isProbabilityMeasure hpos
    ext F hF
    rw [Measure.map_apply ha hF]
    simpa only [univ_inter,measure_univ,one_mul] using hf univ (@MeasurableSet.univ Ω m) F hF
  refine ⟨hL,(Indep_iff ..).mpr ?_⟩
  rintro E F hE ⟨B,hB,rfl⟩
  rw [hf E hE B hB,← Measure.map_apply ha hB,hL]

end LastIterate.OraclePanel
