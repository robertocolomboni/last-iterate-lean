module
public import LastIterate.OraclePanel.CellJoint
public import LastIterate.OraclePanel.CellInputs
/-! Use the user's actual row under the normalized conditional measure
on each non-null cell; return a bound in the original history. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace ProbabilityTheory
universe v a
variable {Ω : Type v} {T : Type a} [mΩ : MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k r n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ} {η : ℝ}
    {w : Fin k → Ω → H} {g : Ω → RowVector d} {b : Ω → ℝ} {X : ℕ → Ω → Packet d k}
    {U : Ω → T} {κ : Kernel T (Packet d k)} [IsMarkovKernel κ]
theorem FixedOracleUniform.on_cell {C₀ A c C γ : ℝ} {Q : ℕ} (hf : FixedOracleUniform.{v,a} C₀ A c C γ Q)
    (h₀ : 0<C₀) (hC : 0≤C) (hQ : 0<Q)
    (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (hW : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (hd : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    {σ J T₀ : Ω → ℕ} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω:WithTop ℕ)))
    (hτ : IsStoppingTime ℱ (fun ω ↦ ((n-J ω:ℕ):WithTop ℕ)))
    {s L t : ℕ} (hL : 0<L) (hs : s+L≤n) (ht : 0<t) (hgeo : ∀ i:Fin r,2*(t*Q^i.val)≤L)
    {I : Set Ω} (hI : MeasurableSet[ℱ s] I) (he : ∀ ω∈I,σ ω=s ∧ J ω=L ∧ T₀ ω=t)
    (hr : C*((d:ℝ)+k+2)≤r) {u v : ℝ} (hu : 2≤u)
    (a : Ω → Fin r → ℕ) (ha : Measurable a) (hrow : ConditionalPanelRow P (ℱ n) Q r T₀ a)
    (hmom : ∀ j,0<j → ∀ᵐ ω ∂P,j≤J ω →
      P[fun w ↦ (panelMotion o η W (n-j) j w)^u|hσ.measurableSpace] ω≤(C₀*η*sqrt (j*u))^u)
    (Cpl : ActualCoupling P ℱ W o hη n J hτ w g b X U κ)
    (hE : ∀ i:Fin r,ActualCompare P ℱ W o hη n (fun ω ↦ 2*(T₀ ω*Q^i.val)) A) :
    ∃ B : Set Ω,MeasurableSet[ℱ n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P (ℱ s) B (C*(r+1)*exp (-u)+C*exp (-c*r)) ∧
      ∀ᵐ ω ∂P,ω∈I → ω∉B →
        PanelVariation (fun l ↦ value o hη W n l ω) n (σ ω) (J ω) (fun i:Fin r ↦ 2*(T₀ ω*Q^i.val)) v →
        LocalConclusions F η γ C v u (baseRisk o hη W n (σ ω) ω) (W n ω) (a ω)
          (fun i ↦ w i ω) (fun i ↦ W (n-a ω i) ω) := by
  have hbs : 0≤C*(r+1)*exp (-u)+C*exp (-c*r) := by positivity
  by_cases hp : P I=0
  · refine ⟨∅,@MeasurableSet.empty _ (ℱ n ⊔ MeasurableSpace.comap a inferInstance),?_,?_⟩
    · simp only [CondSmall,Set.indicator_empty',condExp_zero,Filter.EventuallyLE];exact .of_forall fun _ ↦ hbs
    · have hh : ∀ᵐ ω ∂P,ω∉I := by simpa [ae_iff] using hp
      exact hh.mono fun _ h hi ↦ (h hi).elim
  · let : IsProbabilityMeasure P[|I] := cond_isProbabilityMeasure hp
    let G := ℱ n ⊔ MeasurableSpace.comap a inferInstance
    let : MeasurableSpace Ω := mΩ
    have hG : G≤mΩ := sup_le (ℱ.le n) ha.comap_le
    have hI' := ℱ.mono (by omega : s≤n) _ hI
    obtain ⟨hL',hi⟩ := cell_row (ℱ.le n) hI' hp ha hrow (fun ω hω ↦ (he ω hω).2.2) hQ ht
    obtain ⟨w',g',b',U',cp,hw'⟩ := joint_on_cell ℱ W o hη hτ Cpl hs hI hp (fun ω hω ↦ (he ω hω).2.1)
    have mo := motion_on_cell ℱ W hW o hη hd hσ hs hI hp (fun ω hω ↦ ⟨(he ω hω).1,(he ω hω).2.1⟩) h₀ hu hmom
    have er (i : Fin r) : ForecastCompare P[|I] ℱ W o hη n (2*(t*Q^i.val)) A := compare_on_cell ℱ W o hη (hE i)
      (by have := hgeo i;omega) hI hp (fun ω hh ↦ by rw [(he ω hh).2.2])
    obtain ⟨B,hmB,hcB,hg⟩ := hf ℱ W hW o hη hd hL hs ht hgeo hr hu univ .univ mo a ha hL' hi w' g' b' X U' κ cp er (v:=v)
    have hmi : MeasurableSet[G] I := (show ℱ n≤G from le_sup_left) _ hI'
    refine ⟨I∩B,hmi.inter hmB,cell_small (ℱ.le s) hI hp (hG _ hmB) hbs hcB,?_⟩
    filter_upwards [(cell_ae (ℱ.le s _ hI)).mp hg] with ω hw hiI hn
    have h := hw hiI (mem_univ _) (fun hb ↦ hn ⟨hiI,hb⟩)
    obtain ⟨e₁,e₂,e₃⟩ := he ω hiI
    simpa only [e₁,e₂,e₃,hw' ω hiI] using h
end LastIterate.OraclePanel
