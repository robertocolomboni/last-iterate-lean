module
public import LastIterate.Spectral.DriftSum
public import LastIterate.Localization.Coupling

/-! Locality of the true proximal map in an origin-centred ball. This
does not require the original prefix before s to stay in the ball. -/
@[expose] public section
namespace LastIterate.Spectral.Ball
open Set Metric MeasureTheory ProbabilityTheory Filter Real Refinement
variable {d n : ℕ} {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H K : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {x₀ : H} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}

theorem prox_travel (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    {a₀ : ℝ} (ha₀ : 0<a₀) {x : Euc d} (hx : x∈H) : ‖x-o.prox a₀ ha₀ x‖≤a₀ := by
  have h := support_gain o ha₀ hx
  rw [o.proxDisplacement_eq ha₀] at h
  have hb := (le_abs_self _).trans (p.abs_risk_sub_le hx (o.prox_spec ha₀ x).1)
  rw [one_mul] at hb
  have hp := (div_le_iff₀ ha₀).mp (h.trans hb)
  by_contra! he
  nlinarith only [hp,mul_pos (sub_pos.mpr he) (ha₀.trans he)]

theorem envelope_agrees {F : Euc d → ℝ} (o : ProxObjective H F) (q : ProxObjective K F)
    (hK : K⊆H) {a₀ : ℝ} (ha₀ : 0<a₀) {x : Euc d} (hx : o.prox a₀ ha₀ x∈K) :
    envelopeAt q x a₀=envelopeAt o x a₀ := by
  have he := (q.prox_spec ha₀ x).unique
    (show IsExactProx K F a₀ x (o.prox a₀ ha₀ x) from ⟨hx,(o.prox_spec ha₀ x).2.of_subset hK⟩) ha₀ q.convex
  simp only [envelopeAt,dite_eq_left ha₀,moreau,q.proxDisplacement_eq ha₀,o.proxDisplacement_eq ha₀,he]

noncomputable def domain (H : Set (Euc d)) (R η : ℝ) (k : ℕ) := H∩closedBall 0 (R+2*k*η)
def event (W : ℕ → Ω → H) (s : ℕ) (R : ℝ) : Set Ω := {w | ‖(W s w:Euc d)‖≤R}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem state_radius (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η) {s k : ℕ} (hn : s+k≤n) :
    ∀ᵐ w ∂P,∀ i≤k,‖(W (s+i) w:Euc d)‖≤‖(W s w:Euc d)‖+i*η := by
  filter_upwards [run.steps] with w hw
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have ht : s+i<n := by omega
    have hm := hw.motion hη.le zero_le_one ht (W (s+i) w).2
    change ‖(W (s+i+1) w:Euc d)-W (s+i) w‖≤η*1 at hm
    have h := norm_le_norm_add_norm_sub' (W (s+i+1) w:Euc d) (W (s+i) w:Euc d)
    rw [← Nat.add_assoc]
    push_cast
    linarith only [ih (by omega),h,hm]

omit [IsProbabilityMeasure P] in
theorem restricted_values (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s k : ℕ} (hn : s+k≤n) (R : ℝ)
    (q : ProxObjective (domain H R η k) (populationRisk μ loss)) :
    ∀ᵐ w ∂P,w∈event W s R → ∀ i≤k,∀ a₀ : ℝ,0<a₀ → a₀≤k*η →
      envelopeAt q (W (s+i) w) a₀=envelopeAt o (W (s+i) w) a₀ := by
  filter_upwards [state_radius run hη hn] with w hw ha
  intro i hi t ht htk
  have hx := prox_travel p o ht (W (s+i) w).2
  have h := norm_le_norm_add_norm_sub' (o.prox t ht (W (s+i) w)) (W (s+i) w:Euc d)
  rw [norm_sub_rev] at hx
  apply envelope_agrees o q inter_subset_left ht
  refine ⟨(o.prox_spec ht _).1,?_⟩
  rw [mem_closedBall,dist_zero_right]
  change ‖(W s w:Euc d)‖≤R at ha
  linarith only [hw i hi,ha,h,hx,htk,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ)≤k) hη.le]

end LastIterate.Spectral.Ball

