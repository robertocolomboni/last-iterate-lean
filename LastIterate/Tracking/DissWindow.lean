module

public import LastIterate.Tracking.DissSize

/-! Conditional Lp estimate for the final-window three-quantity maximum at
a fixed start and lag. All constants and the at-start residual are retained. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.diss_fixed_window
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {v : ℝ} (hv : 2 ≤ v)
    {s N m : ℕ} (horizon : s+N ≤ n) (hm : 0 < m) (hmN : m ≤ N) :
    P[fun ω ↦ (dissSize o η W (s+(N-m)) m ω)^v | run.filtration s] ≤ᵐ[P] fun ω ↦
      (7600*η*sqrt m*(sqrt v + ((m:ℝ)/N)^lookBeta * scaledResidual o η N (W s ω)))^v := by
  obtain ⟨l, hlN, hNl, hpath⟩ := orbit_diss_path o hη W s hm hmN
  let d := η*sqrt m
  let γ := ((m:ℝ)/N)^lookBeta
  let u := s+(N-m)
  let ρ := fun ω ↦ scaledResidual o η N (W s ω)
  let B := fun ω ↦ 32*sqrt v + 38*γ*ρ ω
  let q := (1/2:ℝ)^l
  let g := fun j ↦ s+(N-lookSpan m (j+1))
  let L := fun j ↦ lookLag m (j+1)
  let F := fun j ↦ scaledTracking o hη W (g j) (L j)
  let U := scaledTracking o hη W s N
  let V := scaledTracking o hη W u m
  let init := fun ω ↦ q*ρ ω
  let Y := appendThree l F U V init
  let w := appendThree l (fun j ↦ 24*(1/2:ℝ)^j) (28:ℝ) 1 112
  let X := fun ω ↦ dissSize o η W u m ω / d
  have hN := hm.trans_le hmN
  have hd : 0 < d := mul_pos hη (sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  have hγ : 0 ≤ γ := rpow_nonneg (by positivity) _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htab := lookSpan_bounds m l
  have h38 : N ≤ 38*lookLag m l := by rw [lookSpan,lookLag_succ] at hNl; omega
  have hβ : (38:ℝ)^lookBeta ≤ 38 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 38) lookBeta_le_one
  have hdisc : q ≤ 38*γ := (lookback_discount hm hN h38).trans
    (mul_le_mul_of_nonneg_right hβ hγ)
  have hρ₀ (ω) : 0 ≤ ρ ω := by
    dsimp [ρ,scaledResidual]
    rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hN) hη)]
    positivity
  have hB₀ (ω) : 0 ≤ B ω := add_nonneg (by positivity) (mul_nonneg (by positivity) (hρ₀ ω))
  let Good := fun (T : Ω → ℝ) ↦
    (∀ ω, 0 ≤ T ω) ∧ Integrable (fun ω ↦ (T ω)^v) P ∧
      P[fun ω ↦ (T ω)^v | run.filtration s] ≤ᵐ[P] fun ω ↦ (B ω)^v
  have hwgood {a k : ℕ} (ha : s ≤ a) (hk : 0 < k) (hend : a+k ≤ n) :
      Good (scaledTracking o hη W a k) := by
    obtain ⟨h₀,_,hi,hc⟩ := run.scaled_tracking_cond_moment p o hη hv ha hk hend
    refine ⟨h₀,hi,hc.trans (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
    apply rpow_le_rpow (by positivity) _ (by linarith)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hρ₀ ω))
  have hF (j) (hj : j < l) : Good (F j) := by
    have hspan := (lookSpan_mono m (show j+1 ≤ l from hj)).trans hlN
    apply hwgood (Nat.le_add_right ..) (Nat.mul_pos (by positivity) hm)
    change s+(N-lookSpan m (j+1))+lookLag m (j+1) ≤ n
    have := (lookSpan_bounds m (j+1)).1
    omega
  have hU : Good U := hwgood le_rfl hN horizon
  have hV : Good V := hwgood (Nat.le_add_right ..) hm (by dsimp [u]; omega)
  have hinit : Good init := by
    have hR : Measurable[run.filtration s] ρ :=
      (((o.proxDisplacement_lipschitz (mul_pos (Nat.cast_pos.mpr hN) hη)).continuous.measurable.comp
        (measurable_subtype_coe.comp (run.adapted s (by omega)))).div_const _)
    have hi : Measurable[run.filtration s] init := measurable_const.mul hR
    have h₀ (ω) : 0 ≤ init ω := mul_nonneg hq (hρ₀ ω)
    have hcap (ω) : ρ ω ≤ N*η/(η*sqrt N) :=
      div_le_div_of_nonneg_right (p.residual_cap_one o (mul_pos (Nat.cast_pos.mpr hN) hη) (W s ω))
        (by positivity)
    have hint := integrable_bounded_rpow (hi.mono (run.filtration.le s) le_rfl) h₀
      (Filter.Eventually.of_forall (fun ω ↦ mul_le_mul_of_nonneg_left (hcap ω) hq) (f := ae P))
      (show 0 ≤ v by linarith)
    refine ⟨h₀,hint,?_⟩
    rw [condExp_of_stronglyMeasurable (run.filtration.le s) (hi.pow_const v).stronglyMeasurable hint]
    apply Filter.Eventually.of_forall
    intro ω
    exact rpow_le_rpow (h₀ ω) ((mul_le_mul_of_nonneg_right hdisc (hρ₀ ω)).trans
      (le_add_of_nonneg_left (by positivity))) (by linarith)
  have hY (j) (hj : j ∈ Finset.range (l+3)) : Good (Y j) := by
    by_cases h : j < l
    · simpa [Y,appendThree,h] using hF j h
    by_cases h' : j = l
    · simpa [Y,appendThree,h,h'] using hU
    by_cases h'' : j = l+1
    · simpa [Y,appendThree,h,h',h''] using hV
    simpa [Y,appendThree,h,h',h''] using hinit
  have hw (j) (_ : j ∈ Finset.range (l+3)) : 0 ≤ w j := by
    dsimp [w,appendThree]
    split
    · positivity
    · split
      · norm_num
      · split <;> norm_num
  have hwt : ∑ j ∈ Finset.range (l+3), w j ≤ 200 := by
    change ∑ j ∈ Finset.range (l+3), appendThree .. ≤ _
    rw [sum_appendThree, ← Finset.mul_sum]
    have hg (k : ℕ) : ∑ j ∈ Finset.range k, (1/2:ℝ)^j + 2*(1/2:ℝ)^k = 2 := by
      induction k with
      | zero => norm_num
      | succ k ih => rw [Finset.sum_range_succ,pow_succ]; linarith
    linarith [hg l,hq]
  have hdom (ω) : X ω ≤ ∑ j ∈ Finset.range (l+3), w j*Y j ω := by
    have he (j) : w j*Y j ω = appendThree l (fun i ↦ 24*((1/2:ℝ)^i)*F i ω)
        (28*U ω) (V ω) (112*init ω) j := by
      by_cases h : j < l <;> by_cases h' : j=l <;> by_cases h'' : j=l+1 <;>
        simp [w,Y,appendThree,h,h',h'']
    simp only [he,sum_appendThree]
    have hst := dissSize_le_of_start_residual o hη W u hm ω
    have hx : X ω ≤ 4*scaledResidual o η m (W u ω)+V ω := by
      convert div_le_div_of_nonneg_right hst hd.le using 1
      dsimp [scaledResidual,V,scaledTracking,d]
      ring
    have heq : ∑ j ∈ Finset.range l, 24*((1/2:ℝ)^j)*F j ω =
        4*∑ j ∈ Finset.range l, (1/2:ℝ)^j*(6*F j ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    have hmain := hpath ω
    change scaledResidual o η m (W u ω) ≤ _ + q*(7*(4*ρ ω+U ω)) at hmain
    change X ω ≤ 4*∑ j ∈ Finset.range l, (1/2:ℝ)^j*(6*F j ω) + 28*U ω + V ω + 112*(q*ρ ω)
    change scaledResidual o η m (W u ω) ≤
      ∑ j ∈ Finset.range l, (1/2:ℝ)^j*(6*F j ω) + q*(7*(4*ρ ω+U ω)) at hmain
    linarith only [hx,hmain,mul_le_mul_of_nonneg_right hq1 (hU.1 ω)]
  have hXm : Measurable X := (run.dissSize_measurable o hη hm (by dsimp [u]; omega)).div_const d
  have hX₀ (ω) : 0 ≤ X ω := div_nonneg (dissSize_nonneg o hη W u hm ω) hd.le
  have H := condExp_weighted_random_majorant (p := v) (by linarith) (by norm_num : 0<(200:ℝ))
    (Finset.range (l+3)) w hw hwt Y (fun j hj ↦ (hY j hj).1) (fun j hj ↦ (hY j hj).2.1)
    B hB₀ (fun j hj ↦ (hY j hj).2.2) hXm hX₀ (Filter.Eventually.of_forall hdom)
  have hscale : (fun ω ↦ (dissSize o η W u m ω)^v) = d^v • (fun ω ↦ (X ω)^v) := by
    funext ω
    rw [Pi.smul_apply, smul_eq_mul, ← mul_rpow hd.le (hX₀ ω)]
    congr 1
    exact (mul_div_cancel₀ _ hd.ne').symm
  change P[fun ω ↦ (dissSize o η W u m ω)^v | run.filtration s] ≤ᵐ[P] _
  rw [hscale]
  filter_upwards [condExp_smul (μ := P) (d^v) (fun ω ↦ (X ω)^v) (run.filtration s), H]
    with ω h₁ h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h₂ (rpow_nonneg hd.le _)).trans ?_
  rw [← mul_rpow hd.le (mul_nonneg (by norm_num) (hB₀ ω))]
  apply rpow_le_rpow (mul_nonneg hd.le (mul_nonneg (by norm_num) (hB₀ ω))) _ (by linarith)
  change d*(200*(32*sqrt v+38*γ*ρ ω)) ≤ 7600*η*sqrt m*(sqrt v+γ*ρ ω)
  dsimp [d]
  nlinarith only [mul_nonneg hd.le (sqrt_nonneg v)]

end LastIterate
