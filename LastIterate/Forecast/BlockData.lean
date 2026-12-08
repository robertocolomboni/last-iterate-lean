module

public import LastIterate.Forecast.Tensor

/-! Instantiate chronological tensorization and individual moment estimates
on a genuine forecast partition. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.variation_block_data
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {s j N L : ℕ}
    (hn : s+N ≤ n) {v : ℝ} (hv : 2 ≤ v)
    (hlag : ∀ i < L, let K := variationLag j N
      j ≤ K (i+1) ∧ K (i+1)<K i ∧ K i ≤ N) :
    let e := variationBlockError o hη W s j N
    let S := fun w ↦ ∑ i ∈ Finset.range L, (e i w)^2
    (∀ i < L, (∀ w, 0 ≤ e i w) ∧ Measurable (e i) ∧ (∀ᵐ w ∂P, e i w ≤ 2*n) ∧
      Integrable (fun w ↦ (e i w)^v) P ∧
        P[fun w ↦ (e i w)^v | run.filtration s] ≤ᵐ[P] fun _ ↦ (32*sqrt v)^v) ∧
    (∀ w, 0 ≤ S w) ∧ Measurable S ∧ Integrable (fun w ↦ (S w)^v) P ∧
      (P[fun w ↦ exp (S w/256) | run.filtration s] ≤ᵐ[P] fun _ ↦ exp (2*L)) ∧
      P[fun w ↦ (S w)^v | run.filtration s] ≤ᵐ[P] fun _ ↦ (1024*((L:ℝ)+v))^v := by
  intro e S
  let K := variationLag j N
  let u := fun i ↦ s+(N-K i)
  let h := fun i ↦ K i-K (i+1)
  let X := fun i w ↦ exp ((e i w)^2/256)
  let b := (2*(n:ℝ))^2
  have hu₀ : u 0=s := by simp [u,K,variationLag]
  have spec i (hi : i<L) :
      0<h i ∧ h i ≤ K i ∧ u i+h i=u (i+1) ∧ u i + h i ≤ n := by
    obtain ⟨_,h₁,h₂⟩ := hlag i hi
    change K (i+1)<K i at h₁
    change K i≤N at h₂
    dsimp [h,u];omega
  have hdata i (hi : i<L) := run.interval_error_data p o hη (spec i hi).1 (spec i hi).2.1 (spec i hi).2.2.2
  have heM i (hi : i<L) : Measurable[run.filtration (u (i+1))] (e i) := by
    rw [← (spec i hi).2.2.1]
    exact (hdata i hi).2.1
  have heA i (hi : i<L) := (heM i hi).mono (run.filtration.le _) le_rfl
  have he₀ i (hi : i<L) w : 0≤e i w := (hdata i hi).1 w
  have hecap i (hi : i<L) : ∀ᵐ w ∂P, e i w ≤ 2*n := (hdata i hi).2.2.1
  have hsq i (hi : i<L) : ∀ᵐ w ∂P, (e i w)^2 ≤ b :=
    (hecap i hi).mono fun w hw ↦ pow_le_pow_left₀ (he₀ i hi w) hw 2
  have hi' i (hi : i<L) := integrable_bounded_rpow (heA i hi) (he₀ i hi) (hecap i hi) (show 0 ≤ v by linarith)
  have hS : Measurable S := Finset.measurable_sum _ (fun i hi ↦ (heA i (Finset.mem_range.mp hi)).pow_const (2:ℕ))
  have h₀ w : 0 ≤ S w := Finset.sum_nonneg (fun i _ ↦ sq_nonneg (e i w))
  have hScap : ∀ᵐ w ∂P, S w ≤ L*b := by
    have hh (i : {i : ℕ // i<L}) := hsq i i.2
    filter_upwards [ae_all_iff.mpr hh] with w hw
    simpa using Finset.sum_le_sum (s := Finset.range L) (f := fun i ↦ (e i w)^2) (g := fun _ ↦ b)
      (fun i hi ↦ hw ⟨i,Finset.mem_range.mp hi⟩)
  have hSc := condExp_chronological_product run.filtration u L
    (fun i hi ↦ by rw [← (spec i hi).2.2.1];omega) X (B := exp (b/256)) (exp_pos (2:ℝ)).le
    (fun i hi ↦ ((heM i hi).pow_const (2:ℕ) |>.div_const 256).exp) (fun _ _ _ ↦ (exp_pos _).le)
    (fun i hi ↦ (hsq i hi).mono (fun w hw ↦ exp_le_exp.mpr (by gcongr)))
    (fun i hi ↦ (hdata i hi).2.2.2)
  have heq : (fun w ↦ ∏ i ∈ Finset.range L, X i w) = fun w ↦ exp (S w/256) := by
    funext w
    simp only [X,S,Finset.sum_div,exp_sum]
  rw [heq,hu₀,← exp_nat_mul,mul_comm (L:ℝ) 2] at hSc
  refine ⟨?_,h₀,hS,integrable_bounded_rpow hS h₀ hScap (by linarith),hSc,
    condExp_energy_moment (run.filtration.le s) hS h₀ hScap hv L hSc⟩
  intro i hi
  refine ⟨he₀ i hi,heA i hi,hecap i hi,hi' i hi,?_⟩
  have ht := run.scaled_tracking_cond_moment p o hη hv (u := u i) (s := s)
    (Nat.le_add_right ..) (spec i hi).1 (spec i hi).2.2.2
  apply (condExp_mono (m := run.filtration s) (hi' i hi) ht.2.2.1 _).trans ht.2.2.2
  apply Filter.Eventually.of_forall
  intro w
  apply rpow_le_rpow (he₀ i hi w) _ (by linarith)
  apply div_le_div_of_nonneg_left ((trackingError_ge_iff o hη W _ _ _ _).mpr
    ⟨0,Nat.zero_le _,norm_nonneg _⟩) (mul_pos hη (sqrt_pos.mpr (Nat.cast_pos.mpr (spec i hi).1)))
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr (spec i hi).2.1)) hη.le

end LastIterate
