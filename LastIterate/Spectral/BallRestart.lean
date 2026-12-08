module
public import LastIterate.Spectral.BallEnvelope

/-! The event used in the compact-domain reduction is known at the start.
No restriction is placed on states strictly before the starting time. -/
@[expose] public section
namespace LastIterate.Spectral.Ball
open Set Metric MeasureTheory ProbabilityTheory Filter Refinement LastIterate.Localization
variable {d n : ℕ} {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure μ]
    {H K : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {x₀ : H} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}

omit [IsProbabilityMeasure μ] in
theorem event_measurable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    {s : ℕ} (hs : s≤n) (R : ℝ) : MeasurableSet[run.filtration s] (event W s R) :=
  (measurable_subtype_coe.comp (run.adapted s hs)) (show IsClosed (closedBall (0:Euc d) R) from isClosed_closedBall).measurableSet |>.congr
    (by ext w; simp [event, mem_closedBall])

noncomputable def restart (W : ℕ → Ω → H) (z : ℕ → Ω → Z) (s : ℕ) (A : Set Ω)
    (π : Euc d → K) (T : K × Z → K) (a : K) : ℕ → Ω → K := by
  classical
  exact fun t ↦ Nat.rec (fun w ↦ if w∈A then π (W s w) else a)
    (fun j old w ↦ if w∈A then π (W (s+(j+1)) w) else T (old w,z (s+j) w)) t

omit [IsProbabilityMeasure μ] in
theorem restart_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) {s k : ℕ}
    (hn : s+k≤n) {A : Set Ω} (hA : MeasurableSet[run.filtration s] A)
    {π : Euc d → K} (hπ : Measurable π) {T : K × Z → K} (hT : Measurable T) (a : K) :
    ∀ t≤k, Measurable[run.filtration (s+t)] (restart W z s A π T a t) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    exact Measurable.ite hA (hπ.comp (measurable_subtype_coe.comp (run.adapted _ (by omega)))) measurable_const
  | succ i ih =>
    intro hi
    have hm := run.filtration.mono (Nat.le_succ (s+i))
    exact Measurable.ite (run.filtration.mono (show s≤s+(i+1) by omega) _ hA)
      (hπ.comp (measurable_subtype_coe.comp (run.adapted _ (by omega))))
      (hT.comp (((ih (by omega)).mono hm le_rfl).prodMk (run.sample_measurable_succ ⟨s+i,by omega⟩)))

theorem restart_on_ball (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hH : IsClosed H) (hc : Convex ℝ H)
    (hη : 0<η) {s k : ℕ} (hn : s+k≤n) (R : ℝ) (hnK : (domain H R η k).Nonempty) :
    let K := domain H R η k
    let A := event W s R
    IsCompact K ∧ Convex ℝ K ∧ PopulationLossOn K μ loss 1 ∧ MeasurableSet[run.filtration s] A ∧
    ∃ (a : K) (T : K × Z → K) (Y : ℕ → Ω → K), Measurable T ∧
      (∀ q, ProximalModelStep K η 1 q.1 (T q) (fun x ↦ loss x q.2) (fun x ↦ loss x q.2)) ∧
      (∀ t≤k, Measurable[run.filtration (s+t)] (Y t)) ∧
      (∀ᵐ w ∂P, HasSteps K (fun i ↦ Y i w) (fun i x ↦ loss x (z (s+i) w)) η 1 k) ∧
      (∀ᵐ w ∂P, w∈A → ∀ t≤k,(Y t w:Euc d)=W (s+t) w) ∧
      (∀ w,w∉A → Y 0 w=a) ∧ (∀ t w,w∉A → Y (t+1) w=T (Y t w,z (s+t) w)) := by
  classical
  let K := domain H R η k
  let A := event W s R
  have hK : IsClosed K := hH.inter isClosed_closedBall
  have hC : Convex ℝ K := hc.inter (convex_closedBall _ _)
  have hcompact : IsCompact K := (isCompact_closedBall (0:Euc d) _).inter_left hH
  have hA := event_measurable run (show s≤n by omega) R
  have pp := restrict_population p (show K⊆H from inter_subset_left) hC hnK
  obtain ⟨T,hT,hm⟩ := sample_prox pp hK hC hnK hη zero_le_one
  let π := project hK hC hnK
  let a : K := ⟨hnK.choose,hnK.choose_spec⟩
  let Y := restart W z s A π T a
  have hstay : ∀ᵐ w ∂P,w∈A → ∀t≤k,(Y t w:Euc d)=W (s+t) w := by
    filter_upwards [state_radius run hη hn] with w hw hwA
    intro t ht
    have hi : (W (s+t) w:Euc d)∈K := by
      refine ⟨(W _ w).2,?_⟩
      rw [mem_closedBall,dist_zero_right]
      change ‖(W s w:Euc d)‖≤R at hwA
      have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (t:ℝ)≤k) hη.le
      linarith only [hw t ht,hwA,ht',mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hη.le]
    have hp := project_fixed hK hC hnK hi
    cases t <;> simpa [Y,restart,hwA,π] using hp
  have hoff (t : ℕ) (w : Ω) (h : w∉A) : Y (t+1) w=T (Y t w,z (s+t) w) := by simp [Y,restart,h]
  refine ⟨hcompact,hC,pp,hA,a,T,Y,hT,hm,
    restart_adapted run hn hA (project_continuous hK hC hnK).measurable hT a,?_,hstay,?_,hoff⟩
  · filter_upwards [hstay,run.steps] with w hs hw
    intro i hi u hu
    change 2*η*(loss (Y i w) (z (s+i) w)-loss u (z (s+i) w)) ≤
      ‖(Y i w:Euc d)-u‖^2 - ‖(Y (i+1) w:Euc d)-u‖^2 + η^2*1^2
    by_cases h : w∈A
    · rw [hs h i (by omega),hs h (i+1) (by omega)]
      exact hw (s+i) (by omega) u hu.1
    · rw [hoff i w h]
      exact one_step hη (hm (Y i w,z (s+i) w)) hu
  · intro w hw
    change w∉A at hw
    simp [Y,restart,hw]

omit mΩ in
theorem empty_event_of_empty_domain (W : ℕ → Ω → H) {s k : ℕ} (hη : 0≤η) (R : ℝ)
    (hk : ¬(domain H R η k).Nonempty) : event W s R=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  apply hk
  refine ⟨W s w,(W s w).2,?_⟩
  rw [mem_closedBall,dist_zero_right]
  change ‖(W s w:Euc d)‖≤R at hw
  linarith only [hw,mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hη]

end LastIterate.Spectral.Ball
