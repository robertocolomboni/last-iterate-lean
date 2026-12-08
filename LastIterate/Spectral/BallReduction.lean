module
public import LastIterate.Spectral.BallConditional
public import LastIterate.Spectral.Padding

/-! One constructed compact, diameter-two realization for each nonempty
predictable ball, including genuine iid padding beyond the observed horizon. -/
@[expose] public section
namespace LastIterate.Spectral.Ball
open Set Metric MeasureTheory ProbabilityTheory Filter Refinement
variable {d n : ℕ} {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {x₀ : H} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}

structure CompactWindow (P : Measure Ω) (μ : Measure Z) (H : Set (Euc d)) (loss : Euc d → Z → ℝ)
    (η R : ℝ) (s h l : ℕ) (W : ℕ → Ω → H) (z : ℕ → Ω → Z) (G : Filtration ℕ mΩ)
    (expected : Ω → ℝ) where
  a : ℝ
  pos : 0<a
  q : ProxObjective (domain H R η (h+l)) (populationRisk μ loss)
  Y : ℕ → Ω → domain H R η (h+l)
  compact : IsCompact (scaleDomain a (domain H R η (h+l)))
  diameter : ∀ x∈scaleDomain a (domain H R η (h+l)),∀ y∈scaleDomain a (domain H R η (h+l)),‖x-y‖≤2
  population : PopulationLossOn (scaleDomain a (domain H R η (h+l))) μ (lossUnits a loss) 1
  adapted : ∀ t≤h+l, Measurable[G (s+t)] (Y t)
  steps : ∀ᵐ w ∂P, HasSteps (scaleDomain a (domain H R η (h+l))) (fun t ↦ a⁻¹ • (Y t w:Euc d))
    (fun t x ↦ lossUnits a loss x (z (s+t) w)) (η/a) 1 (h+l)
  agrees : ∀ᵐ w ∂P,w∈event W s R → ∀ t≤h+l,(Y t w:Euc d)=W (s+t) w
  fallback : ∃ (anchor : domain H R η (h+l)) (T : domain H R η (h+l) × Z → domain H R η (h+l)),
    Measurable T ∧ (∀ q, ProximalModelStep (domain H R η (h+l)) η 1 q.1 (T q) (fun x ↦ loss x q.2) (fun x ↦ loss x q.2)) ∧
    (∀ w,w∉event W s R → Y 0 w=anchor) ∧ (∀ t w,w∉event W s R → Y (t+1) w=T (Y t w,z (s+t) w))
  conditional : ∀ᵐ w ∂P,w∈event W s R →
    P[gapAt (scaleObjective q pos) (η/a) (fun t u ↦ a⁻¹ • (Y t u:Euc d)) 0 h l|G s] w=a⁻¹*expected w

theorem window_exists (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s h l : ℕ} (hl : 0<l) (hn : s+(h+l)≤n) (R : ℝ) (hnK : (domain H R η (h+l)).Nonempty)
    {expected : Ω → ℝ} (he : P[gapAt o η (fun t u ↦ (W t u:Euc d)) s h l|run.filtration s]=ᵐ[P] expected) :
    Nonempty (CompactWindow P μ H loss η R s h l W z run.filtration expected) := by
  obtain ⟨hk,hc,pp,-,a₀,T,Y,hT,hmodel,hY,hs,hA,hi,hnx⟩ := restart_on_ball run p o.closed o.convex.1 hη hn R hnK
  let a := max 1 (R+2*((h+l:ℕ):ℝ)*η)
  have ha : 0<a := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hu := normalized_ball (k:=h+l) o.closed ha (le_max_right ..)
  let q := pp.proxObjective zero_le_one hc hk.isClosed
  refine ⟨⟨a,ha,q,Y,hu.1,hu.2,loss_units pp ha,hY,?_,hA,⟨a₀,T,hT,hmodel,hi,hnx⟩,?_⟩⟩
  · exact hs.mono fun _ hw ↦ scale_steps ha hw
  · filter_upwards [conditional_units run p o hη hl hn R ha rfl hk q Y hY hA,he] with w hw hw' h
    rw [hw h,hw']

theorem ball_reduction (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s h l : ℕ} (hl : 0<l) (hn : s+h≤n) (R : ℝ) (hnK : (domain H R η (h+l)).Nonempty) :
    let r := s+(h+l)-n
    let ν := Padding.extraLaw μ r
    let f := gapAt o η (fun t u ↦ (W t u:Euc d)) s h l
    ∃ (seed' : InitialInformation (Ω × (Fin r → Z))) (W' : ℕ → Ω × (Fin r → Z) → H)
      (z' : ℕ → Ω × (Fin r → Z) → Z)
      (ext : FiniteSampleRun (P.prod ν) μ H loss η 1 (n+r) x₀ seed' W' z'),
      (∀ t≤n,W' t=W t ∘ Prod.fst) ∧ (∀ t≤n,ext.filtration t=(run.filtration t).comap Prod.fst) ∧
      (∀ t<n,z' t=z t ∘ Prod.fst) ∧ (∀ t,n≤t → t<n+r → ∀ q,
        ProximalModelStep H η 1 (W' t q) (W' (t+1) q) (fun x ↦ loss x (z' t q)) (fun x ↦ loss x (z' t q))) ∧
      Nonempty (CompactWindow (P.prod ν) μ H loss η R s h l W' z' ext.filtration (P[f|run.filtration s] ∘ Prod.fst)) := by
  intro r ν f
  obtain ⟨seed',W',z',ext,hW,hF,hz,hstep⟩ := Padding.exists_extension run p hη zero_le_one o.convex.1 o.closed r
  refine ⟨seed',W',z',ext,hW,hF,hz,hstep,window_exists ext p o hη hl (by dsimp [r]; omega) R hnK ?_⟩
  have hgap : gapAt o η (fun t u ↦ (W' t u:Euc d)) s h l=f ∘ Prod.fst := by
    funext w
    simp only [gapAt,f,Function.comp_apply,hW _ hn,hW s (by omega)]
  have hfi : Integrable f P := by
    have hi t (ht : t≤n) b (hb : 0<b) : Integrable (fun u ↦ envelopeAt o (W t u) b) P := by
      simpa only [envelopeAt,dite_eq_left hb] using run_moreau_integrable run p o hη ht hb
    have hl' : 0<(l:ℝ) := Nat.cast_pos.mpr hl
    exact (hi _ hn _ (mul_pos hη hl')).sub (hi s (by omega) (η*((h:ℝ)+l)) (by positivity))
  rw [hgap,hF s (by omega)]
  exact (Panel.pullback_condExp (measurePreserving_fst (μ:=P) (ν:=ν)) (run.filtration.le s) hfi).symm

end LastIterate.Spectral.Ball
