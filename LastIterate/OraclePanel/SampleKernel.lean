module
public import LastIterate.OraclePanel.Kernel
/-! A common image law chosen before the block. The fresh sample space
need not be standard Borel: only the *observable packet* has this property. -/
@[expose] public section
namespace LastIterate.OraclePanel
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory
variable {A Z Y Ω : Type*} [mA : MeasurableSpace A] [mZ : MeasurableSpace Z]
    [mY : MeasurableSpace Y] {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Z} [IsProbabilityMeasure μ]

noncomputable def imageKernel (μ : Measure Z) [IsProbabilityMeasure μ] (f : A × Z → Y)
    (hf : Measurable f) : Kernel A Y :=
  ⟨fun a ↦ μ.map (fun z ↦ f (a,z)), Measure.measurable_of_measurable_coe _ (fun B hB ↦ by
    change Measurable (fun a ↦ (μ.map (fun z ↦ f (a,z))) B)
    have he a : (μ.map (fun z ↦ f (a,z))) B=μ ((Prod.mk a) ⁻¹' (f ⁻¹' B)) :=
      Measure.map_apply (hf.comp measurable_prodMk_left) hB
    simp_rw [he]
    exact measurable_measure_prodMk_left (hf hB))⟩

instance (f : A × Z → Y) (hf : Measurable f) : IsMarkovKernel (imageKernel μ f hf) where
  isProbabilityMeasure _ := (Measure.isProbabilityMeasure_map_iff (hf.comp measurable_prodMk_left).aemeasurable).mpr inferInstance

theorem image_given [Nonempty Y] [StandardBorelSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Type*} [mB : MeasurableSpace B] {T : Ω → B} (hT : Measurable T) {S : Ω → Z} (hS : Measurable S)
    (hi : IndepFun T S P) (hl : P.map S=μ) {U : B → A} (hU : Measurable U)
    (f : A × Z → Y) (hf : Measurable f) :
    (fun w ↦ condDistrib (fun v ↦ f (U (T v),S v)) T P (T w)) =ᵐ[P]
      fun w ↦ imageKernel μ f hf (U (T w)) := by
  let D : B × Z → B × Y := fun q ↦ (q.1,f (U q.1,q.2))
  have hD : Measurable D :=
    measurable_fst.prodMk (hf.comp ((hU.comp measurable_fst).prodMk measurable_snd))
  let K := (imageKernel μ f hf).comap U hU
  have eq : P.map (fun w ↦ (T w,f (U (T w),S w))) = P.map T ⊗ₘ K := by
    have pair := hi.map_prod_eq_prod_map_map hT.aemeasurable hS.aemeasurable
    rw [hl] at pair
    calc _ = (P.map (fun w ↦ (T w,S w))).map D :=
              (Measure.map_map hD (hT.prodMk hS)).symm
         _ = _ := by
              rw [pair]
              ext B hB
              rw [Measure.map_apply hD hB,Measure.prod_apply (hD hB),Measure.compProd_apply hB]
              apply lintegral_congr
              intro w
              change μ _ = (μ.map (fun z ↦ f (U w,z))) _
              exact (Measure.map_apply (show Measurable (fun z ↦ f (U w,z)) from hf.comp measurable_prodMk_left)
                (measurable_prodMk_left (x:=w) hB)).symm
  have he := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hT
    (hf.comp ((hU.comp hT).prodMk hS)) eq
  exact ae_of_ae_map hT.aemeasurable he

theorem image_conditional [Nonempty Y] [StandardBorelSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m≤mΩ) {S : Ω → Z} (hS : Measurable S)
    (hi : Indep m (mZ.comap S) P) (hl : P.map S=μ) {U : Ω → A} (hU : Measurable[m] U)
    (f : A × Z → Y) (hf : Measurable f) :
    @condDistrib Ω Ω Y mY _ _ mΩ m (fun w ↦ f (U w,S w)) id P _ =ᵐ[P]
      fun w ↦ imageKernel μ f hf (U w) := by
  have hT : @Measurable Ω Ω mΩ m id := measurable_iff_comap_le.mpr (by simpa using hm)
  have hi' : @IndepFun Ω Ω Z mΩ m mZ id S P :=
    (IndepFun_iff_Indep (mβ := m) id S P).mpr (by simpa using hi)
  exact image_given (mB:=m) hT hS hi' hl hU f hf

end LastIterate.OraclePanel
