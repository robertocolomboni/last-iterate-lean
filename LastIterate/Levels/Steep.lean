module

public import LastIterate.Levels.ChargeSum

/-! The two horizon-free large-slope bounds at a prescribed forecast level. -/

public section
namespace LastIterate
open Set Real MeasureTheory Module

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [FiniteDimensional ℝ E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {n : ℕ} {seed : InitialInformation Ω} {W : ℕ → Ω → H}
    {samples : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.charged_bins_probability (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (level z : ℝ) (hz : 10^12*(1+sqrt (finrank ℝ E))≤z) :
    P.real (⋃ b, ⋃ a, steepBinEvent o hη W n level z a b) ≤ 4*exp (-(z^2/10^13)) := by
  let K := exp (-(z^2/10^13))
  have hz' : 10^12≤z := by linarith only [hz,sqrt_nonneg (finrank ℝ E : ℝ)]
  have hK : 0≤K := (exp_pos _).le
  let V := steepBinEvent o hη W n level z
  have hb (a b : ℕ) : P.real (V a b) ≤ (K*(1/2:ℝ)^b)*(1/2:ℝ)^a := by
    have h₁ : 1≤(2:ℝ)^b := one_le_pow₀ (by norm_num)
    have hu : 64≤steepBin z b := by
      dsimp [steepBin]
      have h := le_mul_of_one_le_right (show 0≤z/1248 by linarith only [hz']) h₁
      linarith only [h,hz']
    have hub : steepBin z b≤z*2^b := mul_le_mul_of_nonneg_right (by linarith only [hz'] : z/1248≤z) (by positivity)
    have hsum := run.sum_steep_charge p o hη hdiam a b level z (steepBin z b) (by linarith only [hz']) hu hub
    refine (measureReal_biUnion_finset_le (μ := P) (chargeGroups n a) _).trans
      (hsum.trans ((steep_charge_absorb (finrank ℝ E) a b z hz).trans_eq ?_))
    dsimp only [K];rw [pow_add];ring
  have hin b := probReal_iUnion_geometric P (fun a ↦ V a b) (mul_nonneg hK (by positivity)) (fun a ↦ hb a b)
  have hout := probReal_iUnion_geometric P (fun b ↦ ⋃ a, V a b) (mul_nonneg hK (show 0≤(2:ℝ) by norm_num))
    (fun b ↦ (hin b).trans_eq (by ring))
  change P.real (⋃ b, ⋃ a, V a b)≤4*K
  linarith only [hout]

/-- Manuscript orbit:steep, global and short-lag conclusions under the
original normalized data. The level is arbitrary and no regularity or
independence is postulated for the event of a visit. -/
theorem FiniteSampleRun.orbit_steep (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hconv : Convex ℝ H) (hclosed : IsClosed H)
    (hη : 0<η) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let A := 2/(η*sqrt n)
    ∀ level z : ℝ,
      (10^12*(1+A+sqrt (finrank ℝ E))≤z →
        P.real {w | ∃ s<n, forecastValue o hη W n s w∈Icc level (level+2) ∧
          z≤midpointSlope o hη (n-s) (W s w)} ≤ 4*exp (-(z^2/10^13))) ∧
      (10^12*(1+sqrt (finrank ℝ E))≤z →
        P.real {w | ∃ s<n, n-s≤outerCutoff n A ∧ forecastValue o hη W n s w∈Icc level (level+2) ∧
          z≤midpointSlope o hη (n-s) (W s w)} ≤ 4*exp (-(z^2/10^13))) := by
  intro o A level z
  have hA : 0≤A := by dsimp [A];positivity
  have hd := sqrt_nonneg (finrank ℝ E : ℝ)
  constructor
  · intro hz
    have hz' : 10^12*(1+sqrt (finrank ℝ E))≤z := by linarith only [hz,hA]
    have he := run.steep_visit_cover p o hη hdiam (level := level) (z := z) (by linarith only [hz',hd]) (fun _ ↦ True)
      (fun _ _ m _ _ _ _ _ _ ↦ scaleDetEntry_global hη (m := m) (by dsimp [A] at hz;linarith only [hz,hA,hd]))
    simp only [true_and] at he
    exact (measureReal_mono he).trans (run.charged_bins_probability p o hη hdiam level z hz')
  · intro hz
    have he := run.steep_visit_cover p o hη hdiam (level := level) (z := z) (by linarith only [hz,hd])
      (fun N ↦ N≤outerCutoff n A) (fun _ _ _ hN hel hNj hjN _ hlast ↦ by
        have h := scaleDetEntry_local hη hN hel hNj hjN hlast
        linarith only [hz,hd,h])
    exact (measureReal_mono he).trans (run.charged_bins_probability p o hη hdiam level z hz)

end LastIterate
