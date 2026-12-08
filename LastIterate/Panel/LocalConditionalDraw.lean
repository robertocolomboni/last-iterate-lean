module

public import LastIterate.Panel.LocalPatchedDraw

/-! # Original-space comparison on one prescribed-history cell -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped BigOperators RealInnerProductSpace
universe u v
variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d r k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem end_field_eq (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) :
    run.filtration n = seed.field ⊔ ⨆ i:Fin n,mZ.comap (z i.val) := by
  apply (end_field_le run).antisymm
  refine sup_le le_sup_left (iSup_le fun i ↦ le_trans ?_ le_sup_right)
  apply le_iSup_of_le i
  exact le_iSup (fun _ : i.val<n ↦ mZ.comap (z i.val)) i.isLt

omit [IsProbabilityMeasure μ] in
theorem pullback_field {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) {φ : Ω' → Ω} (hf : MeasurePreserving φ P' P) (s : ℕ) :
    (run.pullback hf).filtration s = (run.filtration s).comap φ := by
  change sampleHistory _ _ s = (sampleHistory _ _ s).comap φ
  simp only [sampleHistory,InitialInformation.pullback,MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]

/-- The original row need not be independent of the trajectory globally:
outside I its distribution can differ. The output exceptional set and its
conditional bound are both on the user's original probability space. -/
theorem local_on_conditional_draw {C₀ c C γ : ℝ} {Q : ℕ}
    (hspec : FixedPanelUniform.{u,v} C₀ c C γ Q)
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    {s J t : ℕ} (hJ : 0<J) (hs : s+J≤n) (ht : 0<t) (hQ : 0<Q) (hT : ∀ b:Fin r,2*(t*Q^b.val)≤J)
    (hr : C*((d:ℝ)+k+2) ≤ r) {u v : ℝ} (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[run.filtration s] I)
    (hm : MotionOn P (run.filtration s) I o W n J η (exp 1*C₀) u)
    (a : Ω → Fin r → ℕ) (ha : Measurable a)
    (hsample : ∀ E, MeasurableSet[run.filtration n] E → E⊆I → ∀ F,MeasurableSet F →
      P (E∩a ⁻¹' F)=P E*(Cross.rowLaw Q r t) F)
    (w : Fin k → Ω → H) (hw : ∀ i,Measurable[run.filtration (n-J)] (w i)) :
    ∃ B : Set Ω, MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P (run.filtration s) B (C*(r+1)*exp (-u)+C*exp (-c*r)) ∧
      ∀ᵐ ω ∂P, ω∈I → ω∉B →
        PanelVariation (fun l ↦ forecastValue o hη W n l ω) n s J (fun b:Fin r ↦ 2*(t*Q^b.val)) v →
        LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*forecastValue o hη W n s ω)
          (W n ω) (a ω) (fun i ↦ w i ω) (fun b ↦ W (n-a ω b) ω) := by
  classical
  let Y := Fin r → ℕ
  let ν := Cross.rowLaw Q r t
  let : IsProbabilityMeasure ν := Cross.rowLaw_probability r hQ ht
  let φ := (Prod.fst : Ω × Y → Ω)
  have hφ : MeasurePreserving φ (P.prod ν) P := measurePreserving_fst
  let run' := run.pullback hφ
  let I' := φ ⁻¹' I
  let X := patchedDraw I a
  have ho j : run'.filtration j = (run.filtration j).comap φ := pullback_field run hφ j
  have hi : MeasurableSet[run'.filtration s] I' := ho s ▸ ⟨I,hI,rfl⟩
  obtain ⟨hX,hL,hind⟩ := patchedDraw_data ν (run.filtration.le n) (run.filtration.mono (by omega : s≤n) _ hI) ha hsample
  have hind' : Indep (MeasurableSpace.comap X inferInstance) ((seed.pullback φ).field ⊔ ⨆ i:Fin n,mZ.comap (z i.val ∘ φ)) (P.prod ν) := by
    rw [← end_field_eq run',ho n]; exact hind.symm
  let w' (i:Fin k) := w i ∘ φ
  have hw' i : Measurable[run'.filtration (n-J)] (w' i) := ho _ ▸ (hw i).comp (Measurable.of_comap_le le_rfl)
  have hm' : MotionOn (P.prod ν) (run'.filtration s) I' o (fun l ↦ W l ∘ φ) n J η (exp 1*C₀) u := by
    intro j hj hjJ
    let D := I∩{ω | (exp 1*C₀)*η*sqrt (j*u) ≤ panelMotion o η W (n-j) j ω}
    have hDm : MeasurableSet D := (run.filtration.le s _ hI).inter (measurableSet_le measurable_const
      ((panelMotion_measurable run o hη hj (by omega : n-j+j≤n)).mono (run.filtration.le _) le_rfl))
    rw [ho]
    exact (fst_condSmall_iff ν (run.filtration.le s) D hDm _).mpr (hm j hj hjJ)
  obtain ⟨B,hB,hcB,hgood⟩ := (hspec run' p o hη hH hc hD hJ hs ht hT hr (v:=v) hu X hX hL hind' w' hw').1 I' hi hm'
  have hIe : MeasurableSet[run'.filtration n] I' := run'.filtration.mono (by omega : s≤n) _ hi
  have htrace := trace_sup_comap (g:=a ∘ φ) hIe (B:=B) (fun _ hh ↦ ite_eq_left (show _∈I from hh)) hB
  rw [ho n,← MeasurableSpace.comap_comp,← MeasurableSpace.comap_sup] at htrace
  obtain ⟨D,hDm,hpre⟩ := htrace
  have hDa : MeasurableSet D := (sup_le (run.filtration.le n) ha.comap_le) _ hDm
  have hBa : MeasurableSet B := (sup_le (run'.filtration.le n) hX.comap_le) _ hB
  have hDc := CondSmall.of_subset (hφ.measurable hDa) hBa (by rw [hpre];exact inter_subset_right) hcB
  rw [ho] at hDc
  refine ⟨D,hDm,(fst_condSmall_iff ν (run.filtration.le s) D hDa _).mp hDc,(fst_ae_iff ν).mp ?_⟩
  filter_upwards [hgood] with q hq
  intro hqI hqD
  have hXeq : X q = a q.1 := ite_eq_left hqI
  have hqB : q∉B := fun he ↦ hqD (show q∈φ ⁻¹' D by rw [hpre];exact ⟨hqI,he⟩)
  simpa only [forecastValue,hXeq,w',φ,Function.comp_apply] using hq hqI hqB

end LastIterate.Panel
