module

public import LastIterate.Panel.LocalStoppedMotion
public import Mathlib.Data.Nat.Pairing

/-! # Past-known random window and scale at a stopping date -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped BigOperators RealInnerProductSpace
universe u v
variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d r k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- Realize the prescribed uniform drawing by an auxiliary row for each
feasible scale, independent of the ordinary experiment. Only the effective
row is used or revealed. Distinct possible rows need not be independent
of each other. The stopping partition incurs no factor for its cells. -/
theorem panel_local_stopped_bank {C₀ c C γ : ℝ} {Q : ℕ} (hC₀ : 0<C₀) (hspec : FixedPanelUniform.{u,v} C₀ c C γ Q)
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    (σ J T : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω:WithTop ℕ)))
    (hJ : Measurable[hσ.measurableSpace] J) (hT : Measurable[hσ.measurableSpace] T)
    (hvJ : ∀ ω,0<J ω ∧ σ ω+J ω≤n ∧ 0<T ω ∧ ∀ b:Fin r, 2*(T ω*Q^b.val)≤J ω)
    (row : ℕ → Ω → Fin r → ℕ)
    (hrow : ∀ t,0<t → (∀ b:Fin r,2*(t*Q^b.val)≤n) →
      Measurable (row t) ∧ P.map (row t) = Cross.rowLaw Q r t ∧
        Indep (MeasurableSpace.comap (row t) inferInstance) (seed.field ⊔ ⨆ i:Fin n,mZ.comap (z i.val)) P)
    (hr : C*((d:ℝ)+k+2) ≤ r) {u v:ℝ} (hu : 2≤u)
    (hmom : ∀ j,0<j → ∀ p:ℝ,2≤p → ∀ᵐ ω ∂P,j≤J ω →
      P[fun w ↦ (panelMotion o η W (n-j) j w)^p | hσ.measurableSpace] ω ≤ (C₀*η*sqrt (j*p))^p)
    (w : Fin k → Ω → H) :
    let τ (ω:Ω) := n-J ω
    let hτ := future_known_stopping run.filtration hσ (τ:=τ) (measurable_const.sub hJ)
      (fun ω ↦ by dsimp [τ];have := (hvJ ω).2.1;omega)
    (∀ i,Measurable[hτ.measurableSpace] (w i)) →
    let a (ω:Ω) := row (T ω) ω
    let V (l:ℕ) := forecastValue o hη W n l
    ∃ B : Set Ω, MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P hσ.measurableSpace B (C*(r+1)*exp (-u)+C*exp (-c*r)) ∧
      ∀ᵐ ω ∂P, ω∉B →
        PanelVariation (fun l ↦ V l ω) n (σ ω) (J ω) (fun b:Fin r ↦ 2*(T ω*Q^b.val)) v →
        LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*V (σ ω) ω)
          (W n ω) (a ω) (fun i ↦ w i ω) (fun b ↦ W (n-a ω b) ω) := by
  classical
  intro τ hτ hw a V
  let code (ω:Ω) := Nat.pair (J ω) (T ω)
  have hmcode : Measurable[hσ.measurableSpace] code :=
    (measurable_of_countable (f:=fun x:ℕ×ℕ ↦ Nat.pair x.1 x.2)).comp (hJ.prodMk hT)
  let valid (s e:ℕ) := 0<e.unpair.1 ∧ s+e.unpair.1≤n ∧ 0<e.unpair.2 ∧ ∀ b:Fin r,2*(e.unpair.2*Q^b.val)≤e.unpair.1
  have hv ω : valid (σ ω) (code ω) := by simpa only [valid,code,Nat.unpair_pair] using hvJ ω
  let cell (s e:ℕ) := code ⁻¹' {e} ∩ {ω | σ ω=s}
  have hmcell s e : MeasurableSet[run.filtration s] (cell s e) :=
    stopped_cell_measurable _ hσ (hmcode (measurableSet_singleton e)) s
  have heq {s e ω} (hh : ω∈cell s e) : σ ω=s ∧ J ω=e.unpair.1 ∧ T ω=e.unpair.2 := by
    have he := congrArg Nat.unpair (show code ω=e from hh.1)
    simp only [code,Nat.unpair_pair] at he
    exact ⟨hh.2,congrArg Prod.fst he,congrArg Prod.snd he⟩
  let bound := C*(r+1)*exp (-u)+C*exp (-c*r)
  let conclusion (ω:Ω) :=
    PanelVariation (fun l ↦ V l ω) n (σ ω) (J ω) (fun b:Fin r ↦ 2*(T ω*Q^b.val)) v →
      LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*V (σ ω) ω)
        (W n ω) (a ω) (fun i ↦ w i ω) (fun b ↦ W (n-a ω b) ω)
  let Good (s e:ℕ) (B:Set Ω) := MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap (row e.unpair.2) inferInstance] B ∧
    CondSmall P (run.filtration s) B bound ∧ ∀ᵐ ω ∂P,ω∈cell s e → ω∉B → conclusion ω
  have hf (s e:ℕ) (hse:valid s e) : ∃ B,Good s e B := by
    obtain ⟨hl₁,hsl,ht₁,hbase⟩ := hse
    let L := e.unpair.1
    let t := e.unpair.2
    let ww (i:Fin k) (ω:Ω) := if τ ω=n-L then w i ω else x₀
    have hww i : Measurable[run.filtration (n-L)] (ww i) := query_at_slice _ hτ (n-L) (w i) (hw i) x₀
    obtain ⟨hmr,hlr,hir⟩ := hrow t ht₁ (fun b ↦ (hbase b).trans (by omega))
    have hmo := stopped_motion_on_cell run p o hη hσ (s:=s) (L:=L) (by dsimp [L];omega) (cell s e)
      (hmcell s e) (fun ω hω ↦ ⟨(heq hω).1,(heq hω).2.1⟩) hC₀ hu (fun j hj ↦ hmom j hj u hu)
    obtain ⟨B,hB,hsmall,hend⟩ := (hspec run p o hη hH hc hD hl₁ hsl ht₁ hbase hr hu (v:=v)
      (row t) hmr hlr hir ww hww).1 (cell s e) (hmcell s e) hmo
    refine ⟨B,hB,hsmall,?_⟩
    filter_upwards [hend] with ω hω
    intro hcell hout
    obtain ⟨h₁,h₂,h₃⟩ := heq hcell
    have hτv : τ ω=n-L := by change n-J ω=n-e.unpair.1;rw [h₂]
    simpa only [conclusion,V,a,ww,hτv,ite_true,h₁,h₂,h₃,t,L] using hω hcell hout
  let D (s e:ℕ) := if h : valid s e then (hf s e h).choose else ∅
  have hD' (s e:ℕ) (hh:valid s e) : Good s e (D s e) := by simpa only [D,dite_eq_left hh] using (hf s e hh).choose_spec
  have hDm (s e:ℕ) (hh:valid s e) : MeasurableSet (D s e) := by
    obtain ⟨h₁,hsl,ht₁,hbase⟩ := hh
    exact (sup_le (run.filtration.le n) (hrow _ ht₁ (fun b ↦ (hbase b).trans (by omega))).1.comap_le) _ (hD' s e ⟨h₁,hsl,ht₁,hbase⟩).1
  let B := {ω | ω∈D (σ ω) (code ω)}
  have hsum : B = ⋃ i : {t:ℕ×ℕ // valid t.1 t.2}, cell i.val.1 i.val.2 ∩ D i.val.1 i.val.2 := by
    ext ω
    constructor
    · intro h;exact mem_iUnion.mpr ⟨⟨(σ ω,code ω),hv ω⟩,⟨rfl,rfl⟩,h⟩
    · intro h
      obtain ⟨i,⟨hc',hs'⟩,he⟩ := mem_iUnion.mp h
      change ω∈D (σ ω) (code ω);rwa [show σ ω=i.val.1 from hs',show code ω=i.val.2 from hc']
  have hmB : MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap a inferInstance] B := by
    rw [hsum]
    apply MeasurableSet.iUnion
    intro i
    have his := i.2.2.1
    have hmem := run.filtration.mono (by omega : i.val.1≤n) _ (hmcell i.val.1 i.val.2)
    exact trace_sup_comap hmem (fun ω hω ↦ by change row i.val.2.unpair.2 ω=row (T ω) ω;rw [(heq hω).2.2])
      _ (hD' _ _ i.2).1
  have hce := condExp_selected_window_indicator (P:=P) run.filtration hσ hmcode D valid hv hDm
  let I := {t:ℕ×ℕ // valid t.1 t.2}
  have hbounds (i:I) := (hD' _ _ i.2).2.1
  have hends (i:I) := (hD' _ _ i.2).2.2
  refine ⟨B,hmB,?_,?_⟩
  · filter_upwards [hce,ae_all_iff.mpr hbounds] with ω he hh
    exact he.le.trans (hh ⟨(σ ω,code ω),hv ω⟩)
  · filter_upwards [ae_all_iff.mpr hends] with ω hh
    exact hh ⟨(σ ω,code ω),hv ω⟩ ⟨rfl,rfl⟩

end LastIterate.Panel
