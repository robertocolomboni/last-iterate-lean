module

public import LastIterate.Cross.BankHistory
public import Mathlib.Probability.Independence.Integration

/-! Lift the same run through a measure-preserving map. In particular
an arbitrary independent bank can be adjoined via a product measure,
with the marginal law of every original trajectory event unchanged. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory

variable {Ω Ω' R Z E : Type*} {a b : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    [mR : MeasurableSpace R] [mZ : MeasurableSpace Z] [NormedAddCommGroup E] [MeasurableSpace E]
    {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η G : ℝ} {P : Measure Ω} {P' : Measure Ω'}
    {n : ℕ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

@[expose] def InitialInformation.pullback (seed : InitialInformation Ω) (φ : Ω' → Ω) :
    InitialInformation Ω' := ⟨seed.field.comap φ⟩

theorem indep_pullback {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P)
    (ha : a≤mΩ) (hb : b≤mΩ) (hab : Indep a b P) : Indep (a.comap φ) (b.comap φ) P' := by
  apply (Indep_iff ..).2
  rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  rw [← preimage_inter,hφ.measure_preimage ((ha _ hs).inter (hb _ ht)).nullMeasurableSet,
    hφ.measure_preimage (ha _ hs).nullMeasurableSet,hφ.measure_preimage (hb _ ht).nullMeasurableSet]
  exact (Indep_iff ..).mp hab _ _ hs ht

theorem map_pullback {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) {B : Type*} [MeasurableSpace B]
    (f : Ω → B) (h : Measurable f) : P'.map (f ∘ φ)=P.map f := by
  rw [← Measure.map_map h hφ.measurable,hφ.map_eq]

theorem FiniteSampleRun.pullback (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) :
    FiniteSampleRun P' μ H loss η G n x₀ (seed.pullback φ) (fun i ↦ W i ∘ φ) (fun i ↦ samples i ∘ φ) := by
  let X := fun i : Fin n ↦ mZ.comap (samples i.val)
  refine ⟨(MeasurableSpace.comap_mono run.seed_le).trans hφ.measurable.comap_le,
    fun i ↦ (run.observed i).comp hφ.measurable,?_,fun i ↦ (map_pullback hφ _ (run.observed i)).trans (run.law i),?_,
    hφ.quasiMeasurePreserving.ae run.initial,?_,hφ.quasiMeasurePreserving.ae run.steps⟩
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ ((run.observed i).comp hφ.measurable).aemeasurable)).2
    have hh := run.iid_independent.map_fun_eq_pi_map (fun i ↦ (run.observed i).aemeasurable)
    rw [← map_pullback hφ _ (Measurable.of_eval run.observed)] at hh
    simp only [map_pullback hφ _ (run.observed _)]
    convert hh using 2
    rfl
  · have hi := indep_pullback hφ run.seed_le (iSup_le (fun i : Fin n ↦ (run.observed i).comap_le)) run.seed_independent
    simpa only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,InitialInformation.pullback] using hi
  · intro t ht
    have h : Measurable[MeasurableSpace.comap φ (sampleHistory seed.field X t)] (W t ∘ φ) :=
      (run.adapted t ht).comp (Measurable.of_comap_le le_rfl)
    have he : (sampleHistory seed.field X t).comap φ =
        sampleHistory (seed.pullback φ).field (fun i : Fin n ↦ mZ.comap (samples i.val ∘ φ)) t := by
      simp only [InitialInformation.pullback,sampleHistory,MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup,
        X,MeasurableSpace.comap_comp]
    rwa [he] at h

theorem FiniteSampleRun.product_bank (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples)
    [IsProbabilityMeasure P] (ν : Measure R) [IsProbabilityMeasure ν] :
    FiniteSampleRun (P.prod ν) μ H loss η G n x₀
      ((seed.pullback Prod.fst).withBank (mR.comap Prod.snd))
      (fun i ↦ W i ∘ Prod.fst) (fun i ↦ samples i ∘ Prod.fst) := by
  have h := run.pullback (measurePreserving_fst (ν := ν))
  apply h.with_independent_bank measurable_snd.comap_le
  have hfs : Indep (mΩ.comap Prod.fst) (mR.comap Prod.snd) (P.prod ν) :=
    (indepFun_prod (μ := P) (ν := ν) (measurable_id : Measurable (id:Ω→Ω)) (measurable_id : Measurable (id:R→R)))
  refine indep_of_indep_of_le hfs.symm le_rfl (sup_le (MeasurableSpace.comap_mono run.seed_le) (iSup_le (fun i ↦ ?_)))
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (run.observed i).comap_le

end LastIterate
