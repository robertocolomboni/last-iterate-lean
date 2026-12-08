module
public import LastIterate.Refined.ActualList
public import LastIterate.Refined.Window
public import LastIterate.Refinement.CalibrationConfig

/-! Local sign/risk certification for the recomputed provisional list on a
true opening. Its failure averages over the full current lag row; it is not
conditioned on acceptance at the later close. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Panel.Commit Real Panel Signs Cross
universe u v
variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d n m r : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

noncomputable def protoPoints (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (x₀ : H) (W : ℕ → Ω → H)
    (hH : Convex ℝ H) (hg : ∀j a,Certifies H (populationRisk μ loss) a (g j a))
    (n Q c : ℕ) (L h z v : ℝ) (i : Fin m) (s : ℕ) (w : Ω × Bank m n (r+1)) (b : Fin m) : H :=
  ⟨protoPrefix g o hη x₀ W n Q c L h z v i s w b,protoPrefix_mem g o hη x₀ W hH hg n Q c L h z v i s w b⟩

theorem actual_panel (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d) (hgm : ∀ j,Measurable (g j))
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    {c₀ C γ L z u v h : ℝ} {Q : ℕ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hQ : 0<Q) (hL : 1≤L) (hzL : z≤L) (hu : 2≤u) (hk : cutoff n Q (r+1) L<n)
    (i : Fin m) (s : ℕ) (hs : s≤n-cutoff n Q (r+1) L) (hr : C*((d:ℝ)+m+2)≤(r+1:ℕ)) :
    let c := n-cutoff n Q (r+1) L
    let P' := P.prod (bankLaw Q m n (r+1))
    let R := actual_stage_run run hQ m (r+1) i.val
    let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let I := levelOpen o hη W' n Q (r+1) c L h z i s
    let t := stopT n Q (r+1) L s
    let K := stageK (Ω := Ω) m n (r+1) i.val t
    let pts := protoPoints g o hη x₀ W hH hg n Q c L h z v i s
    let D := forecastVariation o hη W' n s (n-s-t)
    ∃ B : Set (Ω × Bank m n (r+1)), MeasurableSet B ∧
      CondSmall P' (R.filtration s) B (C*((r+1:ℕ)+1)*exp (-u)+C*exp (-c₀*(r+1:ℕ))) ∧
      ∀ᵐ w ∂P', w∈I → w∉B → D w≤v →
        LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*forecastValue o hη W' n s w)
        (W' n w) (K w) (pts w) (fun b ↦ W' (n-K w b) w) := by
  intro c P' R W' I t K pts D
  let ν := stageLaw (m := m) (n := n) Q (r+1)
  let (k : BankIndex m n) : IsProbabilityMeasure (ν k) := rowLaw_probability _ hQ (by omega)
  let : IsProbabilityMeasure P' := by change IsProbabilityMeasure (P.prod (Measure.pi ν));infer_instance
  obtain ⟨ht,htJ,hhalf,hanc,hclose,hsize,_,_⟩ := stop_room hQ hL hk hs
  change 0<t at ht
  have htn : t≤n := by omega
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
  have hI : MeasurableSet[R.filtration s] I := levelOpen_adapted R p o hη (Nat.sub_le ..) Q (r+1) L h z i s
  obtain ⟨_,_,hlo,_,_,_,_,_⟩ := dyadic_room hQ hL hk (show cutoff n Q (r+1) L≤n-s by omega)
  have hm : MotionOn P' (R.filtration s) I o W' n (stopJ n L s) η (exp 1*4380000) u := by
    intro j hj hjJ
    exact panel_motion_failure R p o hη hhalf he hu (by linarith : 0≤L) hlo hI
      (fun w hw ↦ (levelOpen_slope o hη W' hw).trans hzL) hj hjJ
  have hp (b : Fin m) : Measurable[R.filtration (n-stopJ n L s)] (fun w ↦ pts w b) :=
    ((measurable_pi_apply b).comp (protoPrefix_adapted ν run p o hη g hgm hQ hL hk h z v i s)).subtype_mk
  obtain ⟨B,hB,hprob,hpath⟩ := (hpanel R p o hη hH hc hD (ht.trans_le htJ) (by omega) ht hsize hr hu
    K hkm hl hind (fun b w ↦ pts w b) hp).1 I hI hm
  refine ⟨B,(sup_le (R.filtration.le n) hkm.comap_le) _ hB,hprob,?_⟩
  filter_upwards [hpath] with w hw
  intro hi hb hd
  apply hw hi hb
  have hall a (hs' : s≤a) (ha : a≤n-t) := (within_variation o hη W' n s t hs' ha w).trans hd
  constructor
  · exact hall _ hanc (Nat.sub_le_sub_left htJ n)
  · intro b
    have hb := hsize b
    change 2*(t*Q^b.val)≤stopJ n L s at hb
    apply hall
    · change s≤n-2*(t*Q^b.val)
      omega
    · apply Nat.sub_le_sub_left
      have hh := Nat.le_mul_of_pos_right t (pow_pos hQ b.val)
      change t≤2*(t*Q^b.val)
      omega

end LastIterate.Refined
