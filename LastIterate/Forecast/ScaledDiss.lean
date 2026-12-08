module

public import LastIterate.Forecast.Variation

/-! A random conditional majorant can be restarted at a later date.
Normalized final-window dissipation for reuse in both cutoff estimates. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {m m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem condExp_restart_power {X T B : Ω → ℝ} {c v : ℝ} (hc : 0≤c) (hm : m≤m') (hm' : m'≤mΩ)
    (hT : ∀ w,0≤T w) (hB : ∀ w,0≤B w) (hTi : Integrable (fun w ↦ (T w)^v) P)
    (hlocal : P[fun w ↦ (X w)^v | m'] ≤ᵐ[P] fun w ↦ (c*T w)^v)
    (hbase : P[fun w ↦ (T w)^v | m] ≤ᵐ[P] fun w ↦ (B w)^v) :
    P[fun w ↦ (X w)^v | m] ≤ᵐ[P] fun w ↦ (c*B w)^v := by
  have he : (fun w ↦ (c*T w)^v) = c^v • (fun w ↦ (T w)^v) := by
    funext w;exact mul_rpow hc (hT w)
  rw [he] at hlocal
  have hh := condExp_mono (m := m) integrable_condExp (hTi.smul _) hlocal
  filter_upwards [hh,condExp_condExp_of_le (f := fun w ↦ (X w)^v) (μ := P) hm hm',
    condExp_smul (μ := P) (c^v) (fun w ↦ (T w)^v) m,hbase] with w h₁ h₂ h₃ h₄
  rw [h₂,h₃,Pi.smul_apply,smul_eq_mul] at h₁
  rw [mul_rpow hc (hB w)]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₄ (rpow_nonneg hc _))

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def scaledDiss (o : ProxObjective H (populationRisk μ loss)) (η : ℝ)
    (W : ℕ → Ω → H) (u k : ℕ) (w : Ω) : ℝ :=
  dissSize o η W u k w/(η*sqrt k)

omit [IsProbabilityMeasure P] in
theorem FiniteSampleRun.scaled_diss_data (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) {u k : ℕ} (hk : 0<k) (hn : u+k≤n) :
    let X := scaledDiss o η W u k
    (∀ w,0≤X w) ∧ Measurable X ∧ ∀ᵐ w ∂P, X w≤6*n := by
  intro X
  let d := η*sqrt k
  have hd : 0<d := mul_pos hη (sqrt_pos.mpr (Nat.cast_pos.mpr hk))
  have hd' : η≤d := le_mul_of_one_le_right hη.le (one_le_sqrt.mpr (Nat.one_le_cast.mpr hk))
  refine ⟨fun w ↦ div_nonneg (dissSize_nonneg o hη W u hk w) hd.le,
    (run.dissSize_measurable o hη hk hn).div_const _,?_⟩
  filter_upwards [run.dissSize_cap p o hη] with w hw
  apply (div_le_iff₀ hd).mpr
  exact (hw u k hk hn).trans (mul_le_mul_of_nonneg_left hd' (by positivity))

theorem FiniteSampleRun.diss_scaled_window (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) {s N j : ℕ} (hj : 0<j) (hjN : j≤N) (hn : s+N≤n) {v : ℝ} (hv : 2≤v) :
    P[fun w ↦ (scaledDiss o η W (s+(N-j)) j w)^v | run.filtration s] ≤ᵐ[P] fun w ↦
      (7600*(sqrt v+((j:ℝ)/N)^lookBeta*scaledResidual o η N (W s w)))^v := by
  let d := η*sqrt j
  have hd : 0<d := mul_pos hη (sqrt_pos.mpr (Nat.cast_pos.mpr hj))
  let u := s+(N-j)
  let X := scaledDiss o η W u j
  let B := fun w ↦ 7600*(sqrt v+((j:ℝ)/N)^lookBeta*scaledResidual o η N (W s w))
  have hi : 0<(N:ℝ)*η := mul_pos (Nat.cast_pos.mpr (hj.trans_le hjN)) hη
  have hX w := (run.scaled_diss_data p o hη hj (show u+j≤n by dsimp [u];omega)).1 w
  have hB w : 0≤B w := by
    have hr : 0≤scaledResidual o η N (W s w) := by
      dsimp [scaledResidual];rw [o.proxDisplacement_eq hi];positivity
    dsimp [B]; positivity
  have he : (fun w ↦ (dissSize o η W u j w)^v) = d^v • (fun w ↦ (X w)^v) := by
    funext w
    rw [Pi.smul_apply,smul_eq_mul,← mul_rpow hd.le (hX w)]
    congr 1
    exact (mul_div_cancel₀ _ hd.ne').symm
  have hh := run.diss_fixed_window p o hη hv hn hj hjN
  change P[fun w ↦ (dissSize o η W u j w)^v | run.filtration s] ≤ᵐ[P] _ at hh
  rw [he] at hh
  filter_upwards [hh,condExp_smul (μ := P) (d^v) (fun w ↦ (X w)^v) (run.filtration s)]
    with w h₁ h₂
  rw [h₂,Pi.smul_apply,smul_eq_mul] at h₁
  have hconst : 7600*η*sqrt j*(sqrt v+((j:ℝ)/N)^lookBeta*scaledResidual o η N (W s w)) = d*B w := by
    dsimp [d,B];ring
  rw [hconst,mul_rpow hd.le (hB w)] at h₁
  exact (le_of_mul_le_mul_left h₁ (rpow_pos_of_pos hd v))

end LastIterate
