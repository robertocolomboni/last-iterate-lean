module
public import LastIterate.Refined.PrefixPanel
public import LastIterate.Refined.EnergyEvent

/-! One real opening succeeds jointly for the energy/variation comparison,
its commitment anchor, and the original local panel on small variation.
The exception budget does not count terminal acceptance and is conditional
on the genuine opening history. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Filter Panel.Commit Real Panel Signs Cross Refinement
universe u v
variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d n m r : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

noncomputable def cellGood (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (x₀ : H) (W : ℕ → Ω → H)
    (hH : Convex ℝ H) (hg : ∀j a,Certifies H (populationRisk μ loss) a (g j a))
    (n Q c : ℕ) (L h z v u C γ : ℝ) (i : Fin m) (s : ℕ) (w : Ω × Bank m n (r+1)) : Prop :=
  let V a := forecastValue o hη W n a w.1
  let J := stopJ n L s
  let t := stopT n Q (r+1) L s
  let q := protoCenter o hη W m n (r+1) L i s w
  let Δ := forecastVariation o hη W n s (n-s-t) w.1
  let B := 4*(exp 1*4380000)*sqrt u
  let K := stageK m n (r+1) i.val t w
  Δ≤v/4+(terminalEnvelope o hη W n t w.1-terminalEnvelope o hη W n J w.1) ∧
    supportSlope H (populationRisk μ loss) q≤B/sqrt J ∧ ‖(W n w.1:RowVector d)-q‖≤B*η*sqrt J ∧
    (Δ≤v → LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*V s)
      (W n w.1) K (protoPoints g o hη x₀ W hH hg n Q c L h z v i s w) (fun b ↦ W (n-K b) w.1))

theorem cell_success (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d) (hgm : ∀ j,Measurable (g j))
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    {c₀ C γ L z u v h : ℝ} {Q : ℕ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hQ : 0<Q) (hL : 1≤L) (hz : 0≤z) (hzL : z≤L) (hu : 2≤u) (hv : 0≤v) (hk : cutoff n Q (r+1) L<n)
    (i : Fin m) (s : ℕ) (hs : s≤n-cutoff n Q (r+1) L) (hr : C*((d:ℝ)+m+2)≤(r+1:ℕ))
    (hcost : exp 1*10^12*(1+log 4+6*log (1+L)+u+sqrt u*z)≤v/12)
    (hsmall : 2*(4*(8*(exp 1*4380000)))^2*u≤v/12) :
    let c := n-cutoff n Q (r+1) L
    let P' := P.prod (bankLaw Q m n (r+1))
    let R := actual_stage_run run hQ m (r+1) i.val
    let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let I := levelOpen o hη W' n Q (r+1) c L h z i s
    ∃ B : Set (Ω × Bank m n (r+1)), MeasurableSet B ∧
      CondSmall P' (R.filtration s) B (refineFailure Q (r+1) u c₀ C) ∧
      ∀ᵐ w ∂P', w∈I → w∉B → cellGood g o hη x₀ W hH hg n Q c L h z v u C γ i s w := by
  intro c P' R W' I
  let : IsProbabilityMeasure (bankLaw Q m n (r+1)) := bankLaw_probability _ _ _ hQ
  let : IsProbabilityMeasure P' := by dsimp [P'];infer_instance
  let J := stopJ n L s
  let t := stopT n Q (r+1) L s
  obtain ⟨ht,htJ,hhalf,_,_,_,hspan,hlog⟩ := stop_room hQ hL hk hs
  obtain ⟨_,_,hlo,_,_,_,⟨b,hb⟩,⟨a,ha⟩⟩ := dyadic_room hQ hL hk (show cutoff n Q (r+1) L≤n-s by omega)
  change J=2^b at hb
  change t=2^a at ha
  change t≤J at htJ
  change 0<t at ht
  change 2*J≤n-s at hhalf
  change J≤largeLag (n-s) L at hlo
  change log ((n-s:ℕ)/(J:ℝ))≤_ at hlog
  change J≤span Q (r+1)*t at hspan
  have hcost' : exp 1*(10^12*forecastCost (n-s) J u z)≤v/12 := by
    refine le_trans ?_ hcost
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold forecastCost
    linarith only [hlog]
  have hab : a≤b := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ha ▸ hb ▸ htJ)
  have hI : MeasurableSet[R.filtration s] I := levelOpen_adapted R p o hη (Nat.sub_le ..) Q (r+1) L h z i s
  have hh w (hw : w∈I) := levelOpen_slope o hη W' hw
  obtain ⟨A,hA,hAp,hAg⟩ := window_envelope_good R p o hη hab (by omega : s+(n-s)=n)
    (hb ▸ hhalf) hu hz hzL hv (hb ▸ hlo) I hI hh (hb ▸ hcost') hsmall
  obtain ⟨D,hD',hDp,hDg⟩ := actual_panel run p o hη hH hc hD g hgm hg (v := v) (h := h) hpanel hQ hL hzL hu hk i s hs hr
  refine ⟨D∪A,hD'.union hA,?_,?_⟩
  · have hspan' : (2:ℝ)^b/2^a≤span Q (r+1) := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hJ' : (J:ℝ)=2^b := by exact_mod_cast hb
      have ht' : (t:ℝ)=2^a := by exact_mod_cast ha
      rw [← hJ',← ht']
      exact_mod_cast hspan
    have hratio := div_le_div_of_nonneg_right (log_le_log (by positivity) hspan') (log_pos (by norm_num : (1:ℝ)<2)).le
    have hbd := mul_le_mul_of_nonneg_right (add_le_add_left hratio 1) (exp_nonneg (-u))
    apply (hDp.union hD' hA hAp).trans
    apply Eventually.of_forall
    intro w
    change _≤refineFailure Q (r+1) u c₀ C
    unfold refineFailure
    linarith only [hbd,exp_nonneg (-u)]
  · filter_upwards [hDg] with w hlocal
    intro hw hb'
    obtain ⟨heval,hmot⟩ := hAg w hw (fun h ↦ hb' (Or.inr h))
    rw [← ha,← hb] at heval
    rw [← hb] at hmot
    obtain ⟨hS,hR⟩ := anchor_geometry o hη W' (ht.trans_le htJ) (by omega) (by positivity : 0≤exp 1*4380000) w hmot
    exact ⟨heval,hS,hR,hlocal hw (fun h ↦ hb' (Or.inl h))⟩

end LastIterate.Refined
