module
public import LastIterate.Refined.Cell

/-! Paste the joint exceptions over actual first-crossing cells. Histories
may differ with the ordinal level (only older banks are available), but
the event H1 remains the same ordinary learner event on the product. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Filter Panel.Commit Real Panel Signs Cross Refinement
universe u v
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m c : ℕ}

theorem weighted_partition (ℱ : Fin m → Filtration ℕ mΩ) (τ : Fin m → Ω → ℕ) (A : Set Ω)
    (I : Fin m → Fin (c+1) → Set Ω) (good : Fin m → Fin (c+1) → Ω → Prop)
    (hme : ∀ i s,MeasurableSet[ℱ i s.val] (I i s)) (hτ : ∀ i s w,w∈I i s → τ i w=s.val)
    (hfirst : ∀ i s,I i s⊆A) {ε : ℝ} (hε : 0≤ε)
    (hcell : ∀ i s, ∃ B : Set Ω,MeasurableSet B ∧ CondSmall P (ℱ i s.val) B ε ∧
      ∀ᵐ w ∂P, w∈I i s → w∉B → good i s w) :
    ∃ B : Set Ω,MeasurableSet B ∧ P.real B≤m*ε*P.real A ∧ ∀ᵐ w ∂P,w∉B → ∀ i s,w∈I i s → good i s w := by
  choose B hB hb hg using hcell
  let U i := ⋃ s,I i s∩B i s
  have hm i : MeasurableSet (U i) := .iUnion fun s ↦ ((ℱ i).le _ _ (hme i s)).inter (hB i s)
  have hf i := (weighted_failures (ℱ i) (τ i) (I i) (B i) (hme i) (hτ i) (hB i)
    (fun s ↦ (hb i s).mono (fun _ h _ ↦ h))).trans (mul_le_mul_of_nonneg_left (measureReal_mono (iUnion_subset (hfirst i))) hε)
  refine ⟨⋃ i,U i,.iUnion hm,(measureReal_iUnion_fintype_le (μ := P) U).trans (by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hf i)),?_⟩
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hg i))] with w hw
  exact fun hn i s hi ↦ hw i s hi (fun he ↦ hn (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨s,hi,he⟩⟩))

variable {Z : Type u} [mZ : MeasurableSpace Z] {d n r : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem actual_partition (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d) (hgm : ∀ j,Measurable (g j))
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    {c₀ C γ L z u v h : ℝ} {Q : ℕ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hm : 0<m) (hC : 0≤C) (hQ : 0<Q) (hL : 1≤L) (hh : 0≤h) (hz : 0≤z) (hzL : z≤L)
    (hu : 2≤u) (hv : 0≤v) (hk : cutoff n Q (r+1) L<n) (hr : C*((d:ℝ)+m+2)≤(r+1:ℕ))
    (hcost : exp 1*10^12*(1+log 4+6*log (1+L)+u+sqrt u*z)≤v/12)
    (hsmall : 2*(4*(8*(exp 1*4380000)))^2*u≤v/12) :
    let c := n-cutoff n Q (r+1) L
    let P' := P.prod (bankLaw Q m n (r+1))
    let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let τ := ordinaryTimes o hη W' n m c L h
    let A := ⋃ j : Fin (c+1),firstCell τ ⟨0,hm⟩ (stageOK o hη W' n c z 0) j.val
    ∃ D : Set (Ω × Bank m n (r+1)), MeasurableSet D ∧ P'.real D≤m*(refineFailure Q (r+1) u c₀ C)*P'.real A ∧
      ∀ᵐ w ∂P', w∉D → ∀ i : Fin m,∀ s≤c, w∈levelOpen o hη W' n Q (r+1) c L h z i s →
        cellGood g o hη x₀ W hH hg n Q c L h z v u C γ i s w := by
  intro c P' W' τ A
  let : IsProbabilityMeasure (bankLaw Q m n (r+1)) := bankLaw_probability _ _ _ hQ
  let : IsProbabilityMeasure P' := by dsimp [P'];infer_instance
  let R (i : Fin m) := actual_stage_run run hQ m (r+1) i.val
  let I (i : Fin m) (s : Fin (c+1)) := levelOpen o hη W' n Q (r+1) c L h z i s.val
  have hme i s : MeasurableSet[(R i).filtration s.val] (I i s) :=
    levelOpen_adapted (R i) p o hη (Nat.sub_le ..) Q (r+1) L h z i s.val
  have hfirst i (s : Fin (c+1)) : I i s⊆A := by
    intro w hw
    refine opening_in_first (n := n) (i₀ := (⟨0,hm⟩ : Fin m)) (τ := τ) (fun j w ↦ ?_) (by have := s.2;dsimp [c] at *;omega) hw.2
    apply firstCross_mono
    change 2*L+((0:ℕ)+1:ℝ)*h≤2*L+(j.val+1)*h
    norm_num1
    nlinarith only [mul_nonneg (Nat.cast_nonneg j.val) hh]
  have hε : 0≤refineFailure Q (r+1) u c₀ C := by
    unfold refineFailure
    have hsp : 1≤span Q (r+1) := Nat.mul_pos (by decide) (pow_pos hQ _)
    have := log_nonneg (show (1:ℝ)≤span Q (r+1) from Nat.one_le_cast.mpr hsp)
    positivity
  obtain ⟨D,hD,hp,hgood⟩ := weighted_partition (P := P') (fun i ↦ (R i).filtration) τ A I
    (fun i s ↦ cellGood g o hη x₀ W hH hg n Q c L h z v u C γ i s.val) hme (fun _ _ _ hw ↦ hw.1) hfirst hε
    (fun i s ↦ cell_success run p o hη hH hc hD g hgm hg hpanel hQ hL hz hzL hu hv hk i s.val (by omega) hr hcost hsmall)
  refine ⟨D,hD,hp,?_⟩
  filter_upwards [hgood] with w hw
  exact fun h i s hs ↦ hw h i ⟨s,by omega⟩

end LastIterate.Refined
