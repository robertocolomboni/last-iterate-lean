module
public import LastIterate.Cross.LagBank
public import LastIterate.Panel.LocalPatchedDraw

/-! Disjoint union of genuinely independent old and fresh experiments,
and preservation/reflection of conditional inequalities under projection. -/
@[expose] public section
namespace LastIterate.Spectral.Padding
open Set Filter MeasureTheory ProbabilityTheory
variable {Ω ι κ Y : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem iIndep_sum {a : ι → MeasurableSpace Ω} {b : κ → MeasurableSpace Ω}
    (ha : iIndep a P) (hb : iIndep b P) (hab : Indep (⨆ i,a i) (⨆ j,b j) P) :
    iIndep (Sum.elim a b) P := by
  classical
  apply (iIndep_iff ..).mpr
  intro s f hf
  let A := ⋂ i∈s.toLeft,f (Sum.inl i)
  let B := ⋂ j∈s.toRight,f (Sum.inr j)
  have h₁ i (hi : i∈s.toLeft) : MeasurableSet[a i] (f (Sum.inl i)) := hf _ (Finset.mem_toLeft.mp hi)
  have h₂ i (hi : i∈s.toRight) : MeasurableSet[b i] (f (Sum.inr i)) := hf _ (Finset.mem_toRight.mp hi)
  have hA : MeasurableSet[⨆ i,a i] A := s.toLeft.measurableSet_biInter (fun i hi ↦ le_iSup a i _ (h₁ i hi))
  have hB : MeasurableSet[⨆ i,b i] B := s.toRight.measurableSet_biInter (fun i hi ↦ le_iSup b i _ (h₂ i hi))
  have hid : (⋂ i∈s,f i)=A∩B := by
    ext x;simp only [A,B,mem_iInter,mem_inter_iff,Finset.mem_toLeft,Finset.mem_toRight]
    exact ⟨fun h ↦ ⟨fun i ↦ h _,fun j ↦ h _⟩,fun h i ↦ by cases i with | inl j => exact h.1 j | inr j => exact h.2 j⟩
  rw [hid,(Indep_iff ..).mp hab A B hA hB,show P A=_ from ha.meas_biInter h₁,show P B=_ from hb.meas_biInter h₂,
    ← Finset.prod_disjSum (f := fun i ↦ P (f i)),Finset.toLeft_disjSum_toRight]

variable [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [IsProbabilityMeasure P]

theorem cond_le_of_product (hm : m≤mΩ) {f B : Ω → ℝ} (hf : Integrable f P)
    (hh : (P.prod ν)[f ∘ Prod.fst | m.comap Prod.fst]≤ᵐ[P.prod ν] B ∘ Prod.fst) :
    P[f|m]≤ᵐ[P] B := by
  apply (Panel.fst_ae_iff ν).mp
  filter_upwards [Panel.pullback_condExp (measurePreserving_fst (μ := P) (ν := ν)) hm hf,hh] with w h h'
  exact h.le.trans h'

end LastIterate.Spectral.Padding

