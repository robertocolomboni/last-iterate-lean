module

public import LastIterate.Cross.StageHistory
public import LastIterate.Cross.PanelMotion
public import LastIterate.Panel.Local

/-! The actual local-panel estimate on each predictable first-crossing
cell in the finite product extension. The uniform theorem is applied
to the true old commitments and the actual separately sampled row. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory ProbabilityTheory Panel.Commit Real Panel Signs
universe u v
variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d n m r : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def stageLaw (Q r : ℕ) (i : BankIndex m n) := rowLaw Q r (i.2.val+1)

omit [IsProbabilityMeasure μ] in
theorem actual_stage_run (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) {Q : ℕ}
    (hQ : 0<Q) (m r i : ℕ) :
    FiniteSampleRun (P.prod (bankLaw Q m n r)) μ H loss η 1 n x₀
      (priorSeed (B := Fin r → ℕ) (ι := BankIndex m n) seed stageOf i)
      (fun a ↦ W a ∘ Prod.fst) (fun a ↦ samples a ∘ Prod.fst) := by
  let (k : BankIndex m n) : IsProbabilityMeasure (stageLaw Q r k) := rowLaw_probability _ hQ (by omega)
  exact pastRun (stageLaw Q r) run stageOf i

omit mΩ in
theorem stageK_actual (j : Fin m) {t : ℕ} (ht : 0<t) (htn : t≤n) :
    stageK (Ω := Ω) m n r j.val t=bankRow (j,(⟨t-1,by omega⟩ : Fin n)) := by
  funext w
  simp only [stageK,dite_eq_left (show j.val<m ∧ 0<t ∧ t≤n from ⟨j.2,ht,htn⟩)]

theorem stage_panel (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d) (hgm : ∀ j,Measurable (g j))
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    {c₀ C γ L z u v h : ℝ} {Q : ℕ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hQ : 0<Q) (hL : 1≤L) (hzL : z≤L) (hu : 2≤u) (hk : cutoff n Q (r+1) L<n)
    (i : Fin m) (s : ℕ) (hs : s≤n-cutoff n Q (r+1) L) (hr : C*((d:ℝ)+i.val+2)≤(r+1:ℕ)) :
    let c := n-cutoff n Q (r+1) L
    let P' := P.prod (bankLaw Q m n (r+1))
    let R := actual_stage_run run hQ m (r+1) i.val
    let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let I := stageActive o hη W' n Q (r+1) c L h z i s
    let t := stageT n Q (r+1) L s
    let K := stageK (Ω := Ω) m n (r+1) i.val t
    let points (w) (b : Fin i.val) : H :=
      ⟨stagePrefix g o hη x₀ W m n Q c L h i.val s w b,stagePrefix_mem o hη x₀ W hH g hg m n Q c L h i.val s w b⟩
    ∃ B : Set (Ω × Bank m n (r+1)), MeasurableSet B ∧
      CondSmall P' (R.filtration s) B (C*((r+1:ℕ)+1)*exp (-u)+C*exp (-c₀*(r+1:ℕ))) ∧
      ∀ᵐ w ∂P', w∈I → w∉B → PanelVariation (fun a ↦ forecastValue o hη W' n a w) n s (stageJ n L s)
        (fun b:Fin (r+1) ↦ 2*(t*Q^b.val)) v →
      LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*forecastValue o hη W' n s w)
        (W' n w) (K w) (points w) (fun b ↦ W' (n-K w b) w) := by
  intro c P' R W' I t K points
  let ν := stageLaw (m := m) (n := n) Q (r+1)
  let (k : BankIndex m n) : IsProbabilityMeasure (ν k) := rowLaw_probability _ hQ (by omega)
  let : IsProbabilityMeasure P' := by change IsProbabilityMeasure (P.prod (Measure.pi ν));infer_instance
  obtain ⟨ht,htJ,hhalf,hanc,hclose,_,htn,hsize,_,_⟩ := stage_dates hQ hL hk hs
  change 0<t at ht
  have he : s+(n-s)=n := by omega
  let idx : BankIndex m n := (i,⟨t-1,by omega⟩)
  have hke : K=bankRow idx := stageK_actual i ht htn
  have hkm : Measurable K := hke ▸ bankRow_measurable idx
  have hl : P'.map K = rowLaw Q (r+1) t := by
    rw [hke]
    refine (bankRow_law (P := P) ν idx).map_eq.trans ?_
    change rowLaw _ _ (t-1+1)=_
    rw [Nat.sub_add_cancel ht]
  have hind := (currentRow_indep_experiment ν run stageOf idx).symm
  rw [← hke] at hind
  have hI : MeasurableSet[R.filtration s] I := stageActive_adapted R p o hη (Nat.sub_le ..) Q (r+1) L h z i s
  have hm : MotionOn P' (R.filtration s) I o W' n (stageJ n L s) η (exp 1*4380000) u := by
    intro j hj hjJ
    exact panel_motion_failure R p o hη hhalf he hu (by linarith : 0≤L) le_rfl hI
      (fun w hw ↦ (stageActive_slope o hη W' n Q (r+1) c L h z i s hw).trans hzL) hj hjJ
  have hp (b : Fin i.val) : Measurable[R.filtration (stageAnchor n L s)] (fun w ↦ points w b) :=
    ((measurable_pi_apply b).comp (stagePrefix_adapted ν run p o hη g hgm hQ hL hk h i.val s)).subtype_mk
  obtain ⟨B,hB,hprob,hpath⟩ := (hpanel R p o hη hH hc hD (lt_of_lt_of_le ht htJ) (by omega) ht hsize hr hu
    K hkm hl hind (fun b w ↦ points w b) hp).1 I hI hm
  exact ⟨B,(sup_le (R.filtration.le n) hkm.comap_le) _ hB,hprob,hpath⟩

end LastIterate.Cross

