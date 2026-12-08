module

public import LastIterate.Cross.StageSuccess

/-! Disjoint first-crossing dates eliminate the horizon factor. The
filtration is allowed to differ between stages: each owns only the
earlier part of the auxiliary lag bank. -/

public section
namespace LastIterate.Cross
open Set Filter Real MeasureTheory ProbabilityTheory Panel Signs Panel.Commit
universe u v
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m c : ℕ}

theorem partition_conditional {ε : ℝ} (hε : 0≤ε) (ℱ : Fin m → Filtration ℕ mΩ)
    (τ : Fin m → Ω → ℕ) (I : Fin m → Fin (c+1) → Set Ω) (good : Fin m → Fin (c+1) → Ω → Prop)
    (hme : ∀ i s,MeasurableSet[ℱ i s.val] (I i s)) (hτ : ∀ i s w,w∈I i s → τ i w=s.val)
    (hcell : ∀ i s, ∃ B : Set Ω,MeasurableSet B ∧ CondSmall P (ℱ i s.val) B ε ∧
      ∀ᵐ w ∂P, w∈I i s → w∉B → good i s w) :
    ∃ B : Set Ω, MeasurableSet B ∧ P.real B≤m*ε ∧ ∀ᵐ w ∂P, w∉B → ∀ i s, w∈I i s → good i s w := by
  choose B hB hb hg using hcell
  let D := fun i ↦ ⋃ s,I i s∩B i s
  have hd i : MeasurableSet (D i) := MeasurableSet.iUnion fun s ↦ ((ℱ i).le _ _ (hme i s)).inter (hB i s)
  have hsum i : P.real (D i)≤ε := sum_crossing_failures (ℱ i) (τ i) (I i) (B i) (hme i) (hτ i) (hB i)
    hε (fun s ↦ (hb i s).mono (fun _ h _ ↦ h))
  refine ⟨⋃ i,D i,MeasurableSet.iUnion hd,(measureReal_iUnion_fintype_le (μ := P) D).trans (by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hsum i)),?_⟩
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hg i))] with w hw
  intro hout i s hi
  exact hw i s hi (fun he ↦ hout (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨s,hi,he⟩⟩))

variable {Z : Type u} [mZ : MeasurableSpace Z] {d n r : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem stage_partition (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d) (hgm : ∀ j,Measurable (g j))
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    {c₀ C γ L z u v h : ℝ} {Q : ℕ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hC : 0≤C) (hQ : 0<Q) (hL : 1≤L) (hz : 0≤z) (hzL : z≤L) (hu : 2≤u) (hk : cutoff n Q (r+1) L<n)
    (hr : C*((d:ℝ)+m+2)≤(r+1:ℕ))
    (hv : ∀ s≤n-cutoff n Q (r+1) L,exp 1*(1000000000000*forecastCost (n-s) (stageT n Q (r+1) L s) u z)≤v) :
    let c := n-cutoff n Q (r+1) L
    let P' := P.prod (bankLaw Q m n (r+1))
    let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let ε := (C*((r+1:ℕ)+1)*exp (-u)+C*exp (-c₀*(r+1:ℕ)))+exp (-u)+exp (-u)
    ∃ B : Set (Ω × Bank m n (r+1)), MeasurableSet B ∧ P'.real B≤m*ε ∧
      ∀ᵐ w ∂P', w∉B → ∀ (i : Fin m) (s : Fin (c+1)),
        w∈stageActive o hη W' n Q (r+1) c L h z i s.val →
        stageOutcome o hη W x₀ g hg hH m n Q c L h C γ u v i.val s.val w := by
  intro c P' W' ε
  let : IsProbabilityMeasure (bankLaw Q m n (r+1)) := bankLaw_probability _ _ _ hQ
  let R := fun i : Fin m ↦ actual_stage_run run hQ m (r+1) i.val
  apply partition_conditional (P := P') (show 0≤ε by dsimp only [ε];positivity) (fun i ↦ (R i).filtration)
    (fun i ↦ stageTime o hη W' n c L h i.val)
  · exact fun i s ↦ stageActive_adapted (R i) p o hη (Nat.sub_le ..) Q (r+1) L h z i s.val
  · exact fun _ _ _ hw ↦ hw.1
  · intro i s
    have hs : s.val≤c := by omega
    have hir : C*((d:ℝ)+i.val+2)≤(r+1:ℕ) := (mul_le_mul_of_nonneg_left (by
      have hi : (i.val:ℝ)≤m := Nat.cast_le.mpr i.2.le
      linarith only [hi]) hC).trans hr
    exact stage_success run p o hη hH hc hD g hgm hg hpanel hQ hL hz hzL hu hk i s.val hs hir (hv _ hs)

end LastIterate.Cross

