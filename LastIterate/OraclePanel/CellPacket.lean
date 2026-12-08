module
public import LastIterate.OraclePanel.CellLaw
/-! Conditioning on a past event preserves the *whole* next packet law,
not just finitely many separately tested moments. -/
@[expose] public section
namespace LastIterate.OraclePanel
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory ENNReal
variable {Ω B Y : Type*} [mΩ : MeasurableSpace Ω] [mB : MeasurableSpace B] [mY : MeasurableSpace Y]

theorem restrict_joint (ν : Measure B) [IsFiniteMeasure ν] (K : Kernel B Y) [IsMarkovKernel K]
    {I : Set B} (hI : MeasurableSet I) :
    (ν ⊗ₘ K).restrict (Prod.fst ⁻¹' I) = (ν.restrict I) ⊗ₘ K := by
  apply Measure.ext_prod
  intro S T hS hT
  have he : (S ×ˢ T) ∩ Prod.fst ⁻¹' I = (S∩I) ×ˢ T := by ext p;simp [and_assoc,and_comm]
  rw [Measure.restrict_apply (hS.prod hT),he,Measure.compProd_apply_prod (hS.inter hI) hT,
    Measure.compProd_apply_prod hS hT,Measure.restrict_restrict hS]

theorem cell_given [Nonempty Y] [StandardBorelSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → B} {X : Ω → Y} (hT : Measurable T) (hX : Measurable X) {I : Set B} (hI : MeasurableSet I)
    (hpos : P (T ⁻¹' I)≠0) :
    (fun ω ↦ condDistrib X T (P[|T ⁻¹' I]) (T ω)) =ᵐ[P[|T ⁻¹' I]] (fun ω ↦ condDistrib X T P (T ω)) := by
  let : IsProbabilityMeasure P[|T ⁻¹' I] := cond_isProbabilityMeasure hpos
  let K := condDistrib X T P
  let L (ω : Ω) := (T ω,X ω)
  have hL : Measurable L := hT.prodMk hX
  have joint : P.map L = P.map T ⊗ₘ K := (compProd_map_condDistrib hT.aemeasurable hX.aemeasurable).symm
  have h1 : (P[|T ⁻¹' I]).map L=(P (T ⁻¹' I))⁻¹ • (P.map L).restrict (Prod.fst ⁻¹' I) := by
    rw [ProbabilityTheory.cond,Measure.map_smul,Measure.restrict_map hL (measurable_fst hI)]
    · rfl
    · exact hL.aemeasurable
  have h2 : (P[|T ⁻¹' I]).map T=(P (T ⁻¹' I))⁻¹ • (P.map T).restrict I := by
    rw [ProbabilityTheory.cond,Measure.map_smul,Measure.restrict_map hT hI]
    exact hT.aemeasurable
  have eq : (P[|T ⁻¹' I]).map L=(P[|T ⁻¹' I]).map T ⊗ₘ K := by
    rw [h1,h2,joint,restrict_joint _ K hI,Measure.compProd_smul_left]
  have he := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hT hX eq
  exact ae_of_ae_map hT.aemeasurable he

theorem cell_packet_law [Nonempty Y] [StandardBorelSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Y) (t : ℕ) {I : Set Ω} (hI : MeasurableSet[ℱ t] I)
    (hpos : P I≠0) (hX : Measurable (X t)) :
    let _ : IsProbabilityMeasure P[|I] := cond_isProbabilityMeasure hpos
    newLaw P[|I] ℱ X t =ᵐ[P[|I]] newLaw P ℱ X t := by
  let : IsProbabilityMeasure P[|I] := cond_isProbabilityMeasure hpos
  have hT : @Measurable Ω Ω mΩ (ℱ t) id := Measurable.of_comap_le (by simpa using ℱ.le t)
  exact cell_given (mB:=ℱ t) hT hX hI hpos

end LastIterate.OraclePanel
