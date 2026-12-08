module

public import LastIterate.Panel.LocalWindows
public import LastIterate.Panel.LocalMartingales

/-! # Actual population-risk comparison with the window's proximal forecast -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped RealInnerProductSpace BigOperators

theorem window_sqrt_two_le (j : ℕ) (u : ℝ) : sqrt (2*j*u) ≤ 2*sqrt (j*u) := by
  rw [mul_assoc,sqrt_mul (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_right (by norm_num [sqrt_le_iff]) (sqrt_nonneg _)

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- The same two exceptional events give the window motion and its
empirical-to-population comparison. All exceptional sets lie in the
ordinary experiment's terminal history, not in its auxiliary lag bank. -/
theorem masked_comparison_window (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s₀ s j : ℕ} (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n) {K u : ℝ} (hK : 0<K) (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[run.filtration s₀] I) (h : CondSmall P (run.filtration s₀)
      (I ∩ {ω | K*η*sqrt (j*u) ≤ panelMotion o η W s j ω}) (exp (-u))) :
    ∃ B : Set Ω, MeasurableSet[run.filtration n] B ∧ CondSmall P (run.filtration s₀) B (2*exp (-u)) ∧
      ∀ᵐ ω ∂P, ω∈I → ω∉B → panelMotion o η W s j ω ≤ K*η*sqrt (j*u) ∧
        ∑ l∈Finset.range j, populationRisk μ loss (W (s+l) ω) ≤
          j*(populationRisk μ loss (o.feasibleOrbit hη j (W s ω)) + (5*K^2+24*K+1)*η*u) := by
  let R := K*η*sqrt (j*u)
  have hpos : 0<u := by linarith
  have hR : 0<R := by dsimp [R]; positivity
  let Q (ω : Ω) := o.feasibleOrbit hη j (W s ω)
  let active (l : ℕ) := {ω | ‖(W (s+l) ω:RowVector d)-W s ω‖ ≤ 3*R ∧ ‖(Q ω:RowVector d)-W s ω‖ ≤ 3*R}
  let X l ω := -panelLossDiff μ loss (W (s+l) ω) (Q ω) (z (s+l) ω)
  let M := I ∩ {ω | R ≤ panelMotion o η W s j ω}
  let D := {ω | (4*(3*R))*sqrt (2*j*u) ≤ ∑ l∈Finset.range j,(active l).indicator (X l) ω}
  have hmM : MeasurableSet[run.filtration n] M := (run.filtration.mono (by omega : s₀≤n) _ hI).inter
    (measurableSet_le measurable_const ((panelMotion_measurable run o hη hj hn).mono (run.filtration.mono hn) le_rfl))
  have hmc : CondSmall P (run.filtration s₀) M (exp (-u)) := h
  obtain ⟨hdm,hdc⟩ := stopped_comparison_tail run p hs hj hn Q
    ((o.feasibleOrbit_measurable hη j).comp (run.adapted s (by omega))) (R:=3*R) (by positivity) hpos
  change MeasurableSet[run.filtration n] D at hdm
  change CondSmall P (run.filtration s₀) D (exp (-u)) at hdc
  refine ⟨M∪D,hmM.union hdm,by simpa only [two_mul] using hmc.union (run.filtration.le _ _ hmM) (run.filtration.le _ _ hdm) hdc,?_⟩
  filter_upwards [run.steps] with ω hstep
  intro hi hω
  have hM := (not_le.mp (show ¬ R≤panelMotion o η W s j ω from fun he ↦ hω (.inl ⟨hi,he⟩))).le
  refine ⟨hM,?_⟩
  have hD : (∑ l∈Finset.range j,(active l).indicator (X l) ω) ≤ (4*(3*R))*sqrt (2*j*u) :=
    (lt_of_not_ge (fun he ↦ hω (Or.inr (show ω∈D from he)))).le
  obtain ⟨hr,hw⟩ := panelMotion_bounds o hη W s hj ω hM
  have hq := (o.orbit_est hη (W s ω).2 hj).1 j le_rfl
  change ‖(Q ω:RowVector d)-W s ω‖ ≤ 3*‖_-_‖ at hq
  rw [← o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hj) hη)] at hq
  have hq' := hq.trans (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤3))
  have hact (l) (hl : l∈Finset.range j) : ω∈active l := ⟨(hw l (Finset.mem_range.mp hl).le).trans (by linarith),hq'⟩
  have hcum : (∑ l∈Finset.range j, X l ω) ≤ (4*(3*R))*sqrt (2*j*u) :=
    (Finset.sum_congr rfl (fun l hl ↦ (Set.indicator_of_mem (hact l hl) _).symm)).le.trans hD
  have hscale : (4*(3*R))*sqrt (2*j*u) ≤ 24*K*η*j*u := by
    calc _ ≤ (4*(3*R))*(2*sqrt (j*u)) := by gcongr; exact window_sqrt_two_le j u
         _ = _ := by dsimp [R]; linear_combination (24*K*η)*sq_sqrt (mul_nonneg (Nat.cast_nonneg j) hpos.le)
  have hr₂ : (3*R)^2 = 9*K^2*η^2*(j*u) := by
    dsimp [R]; rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]; ring
  have hd₂ : ‖(W s ω:RowVector d)-Q ω‖^2 ≤ (3*R)^2 := by
    rw [norm_sub_rev]; gcongr
  let Sa := ∑ l∈Finset.range j, (loss (W (s+l) ω) (z (s+l) ω) - loss (Q ω) (z (s+l) ω))
  have ht := hstep.telescope (Q ω).property hn
  change 2*η*Sa ≤ ‖(W s ω:RowVector d)-Q ω‖^2 - ‖(W (s+j) ω:RowVector d)-Q ω‖^2 + j*η^2*1^2 at ht
  let T := ∑ l∈Finset.range j, populationRisk μ loss (W (s+l) ω)
  have he : (∑ l∈Finset.range j, X l ω) = T - j*populationRisk μ loss (Q ω) - Sa := by
    simp only [X,panelLossDiff,T,Sa,neg_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [he] at hcum
  have ha := hcum.trans hscale
  change T ≤ j*(populationRisk μ loss (Q ω) + (5*K^2+24*K+1)*η*u)
  apply (mul_le_mul_iff_right₀ (show 0<2*η by positivity)).mp
  have hj' : 0≤(j:ℝ) := Nat.cast_nonneg j
  nlinarith only [ht,hd₂,hr₂,sq_nonneg ‖(W (s+j) ω:RowVector d)-Q ω‖,
    mul_le_mul_of_nonneg_left ha (show 0≤2*η by positivity),
    mul_nonneg (mul_nonneg (sq_nonneg K) (sq_nonneg η)) (mul_nonneg hj' hpos.le),
    mul_le_mul_of_nonneg_left hu (mul_nonneg hj' (sq_nonneg η))]

/-- The unconditional-on-acceptance source specialization, deriving its
motion exception from the displayed conditional moment. -/
theorem fixed_comparison_window (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s₀ s j : ℕ} (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n) {C₀ u : ℝ} (hC : 0<C₀) (hu : 2≤u)
    (h : P[fun ω ↦ (panelMotion o η W s j ω)^u | run.filtration s₀] ≤ᵐ[P]
      fun _ ↦ (C₀*η*sqrt (j*u))^u) :
    let K := exp 1*C₀
    ∃ B : Set Ω, MeasurableSet[run.filtration n] B ∧ CondSmall P (run.filtration s₀) B (2*exp (-u)) ∧
      ∀ᵐ ω ∂P, ω∉B → panelMotion o η W s j ω ≤ K*η*sqrt (j*u) ∧
        ∑ l∈Finset.range j, populationRisk μ loss (W (s+l) ω) ≤
          j*(populationRisk μ loss (o.feasibleOrbit hη j (W s ω)) + (5*K^2+24*K+1)*η*u) := by
  simpa using masked_comparison_window run p o hη hs hj hn (mul_pos (exp_pos _) hC) hu Set.univ .univ
    (by simpa using panel_motion_exception run p o hη hj hn hC (by linarith : 0<u) h)

end LastIterate.Panel
