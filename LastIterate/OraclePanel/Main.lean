module
public import LastIterate.OraclePanel.OnCell
/-! Local stochastic-oracle comparison on the original enlarged
filtration with the actual stopping date, random prescription, past
comparison packet law and actual conditionally sampled lag row. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace ProbabilityTheory
universe v a

theorem FixedOracleUniform.stopped {C₀ A c C γ : ℝ} {Q : ℕ} (hspec : FixedOracleUniform.{v,a} C₀ A c C γ Q)
    (hC₀ : 0<C₀) (hC : 0≤C) (hQ : 0<Q) : StoppedOracleUniform.{v,a} C₀ A c C γ Q := by
  classical
  intro Ω E mΩ mE P hP d k r n H F η ℱ W hW o hη hd σ J T hσ hJ hT hvJ hr u v hu a ha hl hmom w g b X U κ hκ hτ cp hE target rate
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
    PanelVariation (fun l ↦ value o hη W n l ω) n (σ ω) (J ω) (fun b:Fin r ↦ 2*(T ω*Q^b.val)) v →
    LocalConclusions F η γ C v u (baseRisk o hη W n (σ ω) ω)
      (W n ω) (a ω) (fun i ↦ w i ω) (fun b ↦ W (n-a ω b) ω)
  let Good (s e:ℕ) (B:Set Ω) := MeasurableSet[ℱ n ⊔ MeasurableSpace.comap a inferInstance] B ∧
    CondSmall P (ℱ s) B bound ∧ ∀ᵐ ω ∂P,ω∈cell s e → ω∉B → conclusion ω
  have hf (s e:ℕ) (hse:valid s e) : ∃ B,Good s e B := by
    obtain ⟨hL₀,hsl,ht,hbase⟩ := hse
    exact hspec.on_cell hC₀ hC hQ ℱ W hW o hη hd hσ hτ hL₀ hsl ht hbase (hmcell s e)
      (fun _ hi ↦ heq hi) hr hu a ha hl (fun j hj ↦ hmom j hj u hu) cp hE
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

/-- Source 3127–3164: conclusion of the local comparison, not the
global last-iterate theorem. The numerical choices precede all spaces
and couplings. No sample-loss representation is assumed. -/
theorem panel_oracle (C₀ A : ℝ) (hC₀ : 0<C₀) :
    ∃ c C γ : ℝ,∃ Q : ℕ, 0<c ∧ 0<C ∧ 0<γ ∧ γ≤1 ∧ 8≤Q ∧
      (∃ cₛ Cₛ : ℝ,0<cₛ ∧ 0<Cₛ ∧ OneSidedSignConclusions.{0} cₛ Cₛ γ Q) ∧
      FixedOracleUniform.{v,a} C₀ A c C γ Q ∧ StoppedOracleUniform.{v,a} C₀ A c C γ Q := by
  obtain ⟨c,C,γ,Q,hc,hC,hγ,hγ',hQ,hs,hf⟩ := oracle_fixed.{v,a} C₀ A hC₀
  exact ⟨c,C,γ,Q,hc,hC,hγ,hγ',hQ,hs,hf,hf.stopped hC₀ hC.le (by omega)⟩
end LastIterate.OraclePanel
