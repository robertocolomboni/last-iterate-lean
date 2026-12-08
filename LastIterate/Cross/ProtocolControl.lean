module

public import LastIterate.Cross.StagePartition
public import LastIterate.Panel.SignFraction

/-! Concrete comparison protocol and simultaneous success bound from
the original data. Both the Borel commitment selectors and the local-sign
constants come from their proved uniform theorems. -/

public section
namespace LastIterate.Cross
open Set Filter Real MeasureTheory ProbabilityTheory Panel Signs Panel.Commit
universe u v

theorem protocol_control :
    ∃ c₀ C γ : ℝ, ∃ Q : ℕ, 0<c₀ ∧ 0<C ∧ 0<γ ∧ γ≤1 ∧ 8≤Q ∧
    ∀ {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d n m r : ℕ}
      {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
      {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
      {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
      (_ : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1) (hη : 0<η)
      (hH : Convex ℝ H) (hc : IsClosed H) (_ : Bornology.IsBounded H) {L z u v h : ℝ}
      (_ : 1≤L) (_ : 0≤z) (_ : z≤L) (_ : 2≤u) (_ : cutoff n Q (r+1) L<n)
      (_ : C*((d:ℝ)+m+2)≤(r+1:ℕ))
      (_ : ∀ s≤n-cutoff n Q (r+1) L,exp 1*(1000000000000*forecastCost (n-s) (stageT n Q (r+1) L s) u z)≤v),
      let o := p.proxObjective (by norm_num) hH hc
      let c := n-cutoff n Q (r+1) L
      let P' := P.prod (bankLaw Q m n (r+1))
      let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
      let ε := (C*((r+1:ℕ)+1)*exp (-u)+C*exp (-c₀*(r+1:ℕ)))+exp (-u)+exp (-u)
      ∃ g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d, (∀ j,Measurable (g j)) ∧
      ∃ hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a),
      ∃ B : Set (Ω × Bank m n (r+1)), MeasurableSet B ∧ P'.real B≤m*ε ∧
        ∀ᵐ w ∂P', w∉B → ∀ (i : Fin m) (s : Fin (c+1)), w∈stageActive o hη W' n Q (r+1) c L h z i s.val →
          stageOutcome o hη W x₀ g hg hH m n Q c L h C γ u v i.val s.val w := by
  obtain ⟨c₀,C,γ,Q,hc₀,hC,hγ,hQ,⟨cS,CS,hcS,_,hsign⟩,hpanel⟩ :=
    panel_local_fixed.{u,v} 4380000 (by norm_num)
  have hQ' : 0<Q := by omega
  refine ⟨c₀,C,γ,Q,hc₀,hC,hγ,hsign.gamma_le_one hcS hQ',hQ,?_⟩
  intro Ω Z mΩ mZ d n m r H μ _ loss P _ η seed W samples x₀ run p hη hH hc hD L z u v h hL hz hzL hu hk hr hv o c P' W' ε
  obtain ⟨g,hm,hg⟩ := commitment_maps o r
  exact ⟨g,hm,hg,stage_partition run p o hη hH hc hD g hm hg hpanel hC.le hQ' hL hz hzL hu hk hr hv⟩

end LastIterate.Cross

