module

public import LastIterate.Tracking.DissAggregate
public import Mathlib.MeasureTheory.Order.Lattice

/-! The three quantities in the dissipation lemma, without norm or moment
hypotheses imposed on the data. -/

public section
namespace LastIterate
open Set MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def windowMotion (W : ℕ → Ω → H) (u k : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (k+1)).sup' Finset.nonempty_range_add_one (fun j ↦ ‖(W (u+j) ω:E)-W u ω‖)

/-- Maximum of the two residuals and the path motion over this final window.
Bounding its conditional Lp norm bounds each of the manuscript quantities. -/
@[expose] noncomputable def dissSize (o : ProxObjective H (populationRisk μ loss)) (η : ℝ)
    (W : ℕ → Ω → H) (u k : ℕ) (ω : Ω) : ℝ :=
  max (max (o.proxDisplacement (k*η) (W u ω)) (o.proxDisplacement (k*η) (W (u+k) ω)))
    (windowMotion W u k ω)

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem dissSize_le_of_start_residual (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (u : ℕ) {k : ℕ} (hk : 0 < k) (ω : Ω) :
    dissSize o η W u k ω ≤ 4*o.proxDisplacement (k*η) (W u ω) + trackingError o hη W u k ω := by
  have h₀ : 0 ≤ o.proxDisplacement (k*η) (W u ω) := by
    rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hk) hη)]; positivity
  have he : 0 ≤ trackingError o hη W u k ω :=
    (trackingError_ge_iff o hη W _ _ _ _).mpr ⟨0,Nat.zero_le _,norm_nonneg _⟩
  refine max_le (max_le (by linarith) (shorter_residual_in_window o hη W u hk le_rfl le_rfl ω)) ?_
  apply Finset.sup'_le
  intro j hj
  exact (window_motion_le_three_residual_add_tracking o hη W u hk (by simpa using hj) ω).trans
    (by linarith)

omit mΩ [BorelSpace E] in
theorem PopulationLossOn.residual_cap_one (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) {t : ℝ} (ht : 0 < t) (x : H) :
    o.proxDisplacement t x ≤ t := by
  have hh := o.feasibleOrbit_step_le ht (by norm_num : (0:ℝ) ≤ 1)
    (fun _ hx _ hy ↦ p.abs_risk_sub_le hx hy) 0 x
  rw [o.proxDisplacement_eq ht, norm_sub_rev]
  simpa only [ProxObjective.feasibleOrbit,ProxObjective.orbit_succ,ProxObjective.orbit_zero,mul_one] using hh

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem FiniteSampleRun.dissSize_measurable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {u k : ℕ}
    (hk : 0 < k) (hn : u+k ≤ n) : Measurable (dissSize o η W u k) := by
  have hW (j) (hj : j ≤ n) : Measurable (fun ω ↦ (W j ω:E)) :=
    measurable_subtype_coe.comp ((run.adapted j hj).mono (run.filtration.le j) le_rfl)
  have hR := (o.proxDisplacement_lipschitz (mul_pos (Nat.cast_pos.mpr hk) hη)).continuous.measurable
  exact ((hR.comp (hW u (by omega))).max (hR.comp (hW (u+k) hn))).max
    (Finset.measurable_range_sup'' (fun i (hi : i ≤ k) ↦ ((hW (u+i) (by omega)).sub (hW u (by omega))).norm))

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem dissSize_nonneg (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (u : ℕ) {k : ℕ} (hk : 0 < k) (ω : Ω) : 0 ≤ dissSize o η W u k ω := by
  have h₀ : 0 ≤ o.proxDisplacement (k*η) (W u ω) := by
    rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hk) hη)]; positivity
  exact h₀.trans ((le_max_left ..).trans (le_max_left ..))

omit [IsProbabilityMeasure P] [BorelSpace E] in
theorem FiniteSampleRun.dissSize_cap (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∀ u k : ℕ, 0 < k → u+k ≤ n → dissSize o η W u k ω ≤ 6*n*η := by
  filter_upwards [run.tracking_error_cap p o hη] with ω hh
  intro u k hk hn
  have hr := p.residual_cap_one o (mul_pos (Nat.cast_pos.mpr hk) hη) (W u ω)
  have h₁ := dissSize_le_of_start_residual o hη W u hk ω
  have hkn : (k:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  linarith only [hr,h₁,hh u k hn,mul_le_mul_of_nonneg_right hkn hη.le]

end LastIterate
