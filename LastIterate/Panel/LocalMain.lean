module

public import LastIterate.Panel.LocalConditionalDraw
public import LastIterate.Panel.SignFraction

/-! # Complete local panel: a stopping start, history-known lengths, and the actual conditional draw -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped BigOperators RealInnerProductSpace
universe u v

/-- Given the whole ordinary learner field, the conditional law of the
actual row is the product of the prescribed uniform half-interval laws.
The bases are known at the start. This expresses independent drawing
from the learner/future without postulating counterfactual bank rows. -/
@[expose] def ConditionalPanelRow {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) (Q r : ℕ) (T : Ω → ℕ) (a : Ω → Fin r → ℕ) : Prop := by
  let : MeasurableSpace Ω := mΩ
  exact ∀ F,MeasurableSet F →
    P[(a ⁻¹' F).indicator (fun _ ↦ (1:ℝ)) | m] =ᵐ[P]
      fun ω ↦ (Cross.rowLaw Q r (T ω)).real F

theorem ConditionalPanelRow.on_cell {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m≤mΩ) {Q r t:ℕ} {T : Ω → ℕ} {a : Ω → Fin r → ℕ}
    (h : ConditionalPanelRow P m Q r T a) (ha : Measurable a) {I : Set Ω} (hv : ∀ ω∈I,T ω=t)
    (hQ : 0<Q) (ht : 0<t) :
    ∀ E,MeasurableSet[m] E → E⊆I → ∀ F,MeasurableSet F → P (E∩a ⁻¹' F)=P E*(Cross.rowLaw Q r t) F := by
  let ν := Cross.rowLaw Q r t
  let : IsProbabilityMeasure ν := Cross.rowLaw_probability _ hQ ht
  intro E hE hsub F hF
  let X := (a ⁻¹' F).indicator (fun _ ↦ (1:ℝ))
  have hd : MeasurableSet (a ⁻¹' F) := ha hF
  have hi : Integrable X P := (integrable_const _).indicator hd
  have he := setIntegral_condExp (μ:=P) hm hi hE
  have hval : ∫ ω in E,P[X|m] ω ∂P = ∫ _ in E,ν.real F ∂P := by
    apply setIntegral_congr_ae (hm _ hE)
    filter_upwards [h F hF] with ω hω hωE
    exact hω.trans (by rw [hv ω (hsub hωE)])
  rw [he,show X=(a ⁻¹' F).indicator (fun _ ↦ (1:ℝ)) from rfl,integral_indicator hd,
    Measure.restrict_restrict hd,integral_const,integral_const] at hval
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top ν _))).mp
  simpa [ENNReal.toReal_mul,smul_eq_mul,inter_comm,measureReal_def,ν] using hval

theorem pointwise_outside {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B : Set Ω} (hB : MeasurableSet B) {b:ℝ} (hc : CondSmall P m B b)
    {good : Ω → Prop} (hg : ∀ᵐ ω ∂P,ω∉B → good ω) :
    ∃ D : Set Ω,MeasurableSet D ∧ CondSmall P m D b ∧ ∀ ω∉D,good ω := by
  classical
  obtain ⟨N,hs,hN,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hne : ∀ᵐ ω ∂P, ω∉N := by simpa [ae_iff] using h₀
  have he : (B∪N).indicator (fun _ ↦ (1:ℝ)) =ᵐ[P] B.indicator (fun _ ↦ 1) := by
    filter_upwards [hne] with ω hω
    by_cases hh:ω∈B <;> simp [hh,hω]
  refine ⟨B∪N,hB.union hN,(condExp_congr_ae (m:=m) he).le.trans hc,?_⟩
  intro ω hω
  by_contra hbad
  exact hω (.inr (hs (show ¬(ω∉B → good ω) from fun h ↦ hbad (h (fun he ↦ hω (.inl he)))) ))

@[expose] def StoppedPanelUniform (C₀ c C γ : ℝ) (Q : ℕ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {d r k n : ℕ} {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (_ : Convex ℝ H) (_ : IsClosed H) (_ : Bornology.IsBounded H)
    (σ J T : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω:WithTop ℕ)))
    (hJ : Measurable[hσ.measurableSpace] J) (_ : Measurable[hσ.measurableSpace] T)
    (hvJ : ∀ ω,0<J ω ∧ σ ω+J ω≤n ∧ 0<T ω ∧ ∀ b:Fin r,2*(T ω*Q^b.val)≤J ω)
    (_ : C*((d:ℝ)+k+2)≤r) {u v:ℝ} (_ : 2≤u)
    (a : Ω → Fin r → ℕ) (_ : Measurable a)
    (_ : ConditionalPanelRow P (run.filtration n) Q r T a)
    (_ : ∀ j,0<j → ∀ p:ℝ,2≤p → ∀ᵐ ω ∂P,j≤J ω →
      P[fun w ↦ (panelMotion o η W (n-j) j w)^p | hσ.measurableSpace] ω ≤ (C₀*η*sqrt (j*p))^p)
    (w : Fin k → Ω → H),
    let τ (ω:Ω) := n-J ω
    let hτ := future_known_stopping run.filtration hσ (τ:=τ) (measurable_const.sub hJ)
      (fun ω ↦ by dsimp [τ];have := (hvJ ω).2.1;omega)
    (∀ i,Measurable[hτ.measurableSpace] (w i)) →
    let good (ω:Ω) :=
        PanelVariation (fun l ↦ forecastValue o hη W n l ω) n (σ ω) (J ω) (fun b:Fin r ↦ 2*(T ω*Q^b.val)) v →
        LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*forecastValue o hη W n (σ ω) ω)
          (W n ω) (a ω) (fun i ↦ w i ω) (fun b ↦ W (n-a ω b) ω)
    let budget := C*(r+1)*exp (-u)+C*exp (-c*r)
    (∃ B : Set Ω, MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P hσ.measurableSpace B budget ∧ ∀ᵐ ω ∂P, ω∉B → good ω) ∧
    ∃ D : Set Ω, MeasurableSet D ∧ CondSmall P hσ.measurableSpace D budget ∧ ∀ ω∉D,good ω

theorem FixedPanelUniform.stopped {C₀ c C γ : ℝ} {Q : ℕ} (hspec : FixedPanelUniform.{u,v} C₀ c C γ Q)
    (hC₀ : 0<C₀) (hQ : 0<Q) : StoppedPanelUniform.{u,v} C₀ c C γ Q := by
  classical
  intro Ω Z mΩ mZ P hP μ hμ d r k n H loss η seed W z x₀ run p o hη hH hc hD σ J T hσ hJ hT hvJ hr u v hu a ha hl hmom w τ hτ hw target rate
  let ℱ := run.filtration
  let code (ω:Ω) := Nat.pair (J ω) (T ω)
  have hmcode : Measurable[hσ.measurableSpace] code :=
    (measurable_of_countable (f:=fun x:ℕ×ℕ ↦ Nat.pair x.1 x.2)).comp (hJ.prodMk hT)
  let valid (s e:ℕ) := 0<e.unpair.1 ∧ s+e.unpair.1≤n ∧ 0<e.unpair.2 ∧ ∀ b:Fin r,2*(e.unpair.2*Q^b.val)≤e.unpair.1
  have hv ω : valid (σ ω) (code ω) := by simpa only [valid,code,Nat.unpair_pair] using hvJ ω
  let cell (s e:ℕ) := code ⁻¹' {e} ∩ {ω | σ ω=s}
  have hmcell s e : MeasurableSet[ℱ s] (cell s e) := stopped_cell_measurable _ hσ (hmcode (measurableSet_singleton e)) s
  have heq {s e ω} (hh : ω∈cell s e) : σ ω=s ∧ J ω=e.unpair.1 ∧ T ω=e.unpair.2 := by
    have he := congrArg Nat.unpair (show code ω=e from hh.1)
    simp only [code,Nat.unpair_pair] at he
    exact ⟨hh.2,congrArg Prod.fst he,congrArg Prod.snd he⟩
  let bound := C*(r+1)*exp (-u)+C*exp (-c*r)
  let conclusion (ω:Ω) :=
    PanelVariation (fun l ↦ forecastValue o hη W n l ω) n (σ ω) (J ω) (fun b:Fin r ↦ 2*(T ω*Q^b.val)) v →
    LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*forecastValue o hη W n (σ ω) ω)
      (W n ω) (a ω) (fun i ↦ w i ω) (fun b ↦ W (n-a ω b) ω)
  let Good (s e:ℕ) (B:Set Ω) := MeasurableSet[ℱ n ⊔ MeasurableSpace.comap a inferInstance] B ∧
    CondSmall P (ℱ s) B bound ∧ ∀ᵐ ω ∂P,ω∈cell s e → ω∉B → conclusion ω
  have hf (s e:ℕ) (hse:valid s e) : ∃ B,Good s e B := by
    obtain ⟨hL₀,hsl,ht,hbase⟩ := hse
    let L := e.unpair.1
    let t := e.unpair.2
    let ww (i:Fin k) (ω:Ω) := if τ ω=n-L then w i ω else x₀
    have hww i : Measurable[ℱ (n-L)] (ww i) := query_at_slice _ hτ (n-L) (w i) (hw i) x₀
    have hmo := stopped_motion_on_cell run p o hη hσ (s:=s) (L:=L) (by dsimp [L];omega) (cell s e)
      (hmcell s e) (fun ω hω ↦ ⟨(heq hω).1,(heq hω).2.1⟩) hC₀ hu (fun j hj ↦ hmom j hj u hu)
    obtain ⟨B,hB,hsmall,hend⟩ := local_on_conditional_draw hspec run p o hη hH hc hD hL₀ hsl ht hQ hbase hr (v:=v) hu
      (cell s e) (hmcell s e) hmo a ha (hl.on_cell (ℱ.le n) ha (fun _ hω ↦ (heq hω).2.2) hQ ht) ww hww
    refine ⟨B,hB,hsmall,?_⟩
    filter_upwards [hend] with ω hω
    intro hcell hout
    obtain ⟨h₁,h₂,h₃⟩ := heq hcell
    have hτv : τ ω=n-L := by change n-J ω=n-e.unpair.1;rw [h₂]
    simpa only [conclusion,ww,hτv,ite_true,h₁,h₂,h₃,t,L] using hω hcell hout
  let D (s e:ℕ) := if h : valid s e then (hf s e h).choose else ∅
  have hD' (s e:ℕ) (hh:valid s e) : Good s e (D s e) := by simpa only [D,dite_eq_left hh] using (hf s e hh).choose_spec
  have hDm s e (hh:valid s e) : MeasurableSet (D s e) := (sup_le (ℱ.le n) ha.comap_le) _ (hD' s e hh).1
  let B := {ω | ω∈D (σ ω) (code ω)}
  let IX := {t:ℕ×ℕ // valid t.1 t.2}
  have hsum : B = ⋃ i : IX, cell i.val.1 i.val.2 ∩ D i.val.1 i.val.2 := by
    ext ω
    constructor
    · intro h;exact mem_iUnion.mpr ⟨⟨(σ ω,code ω),hv ω⟩,⟨rfl,rfl⟩,h⟩
    · intro h
      obtain ⟨i,⟨hc',hs'⟩,he⟩ := mem_iUnion.mp h
      change ω∈D (σ ω) (code ω);rwa [show σ ω=i.val.1 from hs',show code ω=i.val.2 from hc']
  have hmB : MeasurableSet[ℱ n ⊔ MeasurableSpace.comap a inferInstance] B := by
    rw [hsum]
    apply MeasurableSet.iUnion
    intro i
    have his := i.2.2.1
    exact ((show ℱ i.val.1≤ℱ n ⊔ MeasurableSpace.comap a inferInstance from (ℱ.mono (by omega)).trans le_sup_left)
      _ (hmcell i.val.1 i.val.2)).inter (hD' _ _ i.2).1
  have hce := condExp_selected_window_indicator (P:=P) ℱ hσ hmcode D valid hv hDm
  have hbounds (i:IX) := (hD' _ _ i.2).2.1
  have hends (i:IX) := (hD' _ _ i.2).2.2
  have hsmall : CondSmall P hσ.measurableSpace B bound := by
    filter_upwards [hce,ae_all_iff.mpr hbounds] with ω he hh
    exact he.le.trans (hh ⟨(σ ω,code ω),hv ω⟩)
  have hgood : ∀ᵐ ω ∂P,ω∉B → conclusion ω := by
    filter_upwards [ae_all_iff.mpr hends] with ω hh
    exact hh ⟨(σ ω,code ω),hv ω⟩ ⟨rfl,rfl⟩
  exact ⟨⟨B,hmB,hsmall,hgood⟩,pointwise_outside ((sup_le (ℱ.le n) ha.comap_le) _ hmB) hsmall hgood⟩

/-- Boxed panel:local including arbitrary history-measurable prescribed
lengths, on the original space with only the law of the row actually
drawn. The conditional masked fixed-length form is available at the same
constants for charging crossings. -/
theorem panel_local (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ c C γ : ℝ, ∃ Q : ℕ, 0<c ∧ 0<C ∧ 0<γ ∧ γ≤1 ∧ 8≤Q ∧
      (∃ cₛ Cₛ : ℝ, 0<cₛ ∧ 0<Cₛ ∧ OneSidedSignConclusions.{u} cₛ Cₛ γ Q) ∧
      FixedPanelUniform.{u,v} C₀ c C γ Q ∧ StoppedPanelUniform.{u,v} C₀ c C γ Q := by
  obtain ⟨c,C,γ,Q,hc,hC,hγ,hQ,⟨cₛ,Cₛ,hcₛ,hCₛ,hs⟩,hf⟩ := panel_local_fixed.{u,v} C₀ hC₀
  exact ⟨c,C,γ,Q,hc,hC,hγ,hs.gamma_le_one hcₛ (by omega),hQ,⟨cₛ,Cₛ,hcₛ,hCₛ,hs⟩,hf,hf.stopped hC₀ (by omega)⟩

end LastIterate.Panel
