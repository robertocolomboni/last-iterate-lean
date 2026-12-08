module
public import LastIterate.Cross.CutFailure
public import LastIterate.Cross.Dates

/-! In the expectation iteration the cut lag varies with L. Use the true
L2 increment and retain linear A (the coarser high-confidence A^2 bound
would be insufficient for the last numerical integration). -/
@[expose] public section
namespace LastIterate.Refined
open Set Filter Real MeasureTheory ProbabilityTheory Cross
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem cut_tail (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (hH : Convex ℝ H) (hc : IsClosed H) (hη : 0<η) (hdiam : ∀ x∈H,∀y∈H,‖x-y‖≤2) (hn : 0<n)
    {Q r d : ℕ} (hQ : 0<Q) {L B : ℝ} (hL : 0<L) (hB : 0≤B) (hspan : log (span Q r)≤B*d) :
    let o := p.proxObjective zero_le_one hH hc
    let V := forecastValue o hη W n
    let A := 2/(η*sqrt n)
    let k := cutoff n Q r L
    P.real {w | L/2<max (V n w-V (n-k) w) 0}≤(10^18*(1+B)*(1+d+log (1+L)+A)/L)^2 := by
  intro o V A k
  obtain ⟨hk,hkn,hlog⟩ := cutoff_bounds (r := r) hn hQ hL.le
  change 0<k at hk
  change k≤n at hkn
  change log (k:ℝ)≤_ at hlog
  let S := fun w ↦ max (V n w-V (n-k) w) 0
  have hV s (hs : s≤n) : Measurable (V s) := (run.forecastValue_adapted p o hη hs n).mono (run.filtration.le _) le_rfl
  have hS : Measurable S := ((hV n le_rfl).sub (hV (n-k) (Nat.sub_le ..))).max measurable_const
  have hcap : ∀ᵐ w ∂P,S w≤2*n := by
    filter_upwards [run.forecastVariation_cap p o hη] with w hx
    have h := hx (n-k) k (by omega)
    have hh := Finset.le_sup' (fun i ↦ |V (n-k+i) w-V (n-k) w|) (s := Finset.range (k+1)) (b := k) (by simp)
    rw [Nat.sub_add_cancel hkn] at hh
    exact max_le ((le_abs_self _).trans (hh.trans h)) (by positivity)
  have h₀ w : 0≤S w := le_max_right ..
  have hsI : Integrable (fun w ↦ S w^2) P := by
    simpa only [rpow_two] using integrable_bounded_rpow hS h₀ hcap (by norm_num : (0:ℝ)≤2)
  have hnorm := run.orbit_cut p hH hc hη hdiam hk hkn 2 le_rfl
  change (∫ w,(S w)^(2:ℝ) ∂P)^((2:ℝ)⁻¹)≤200000000000000*cutoffCost η 2 k n at hnorm
  let C := 10^18*(1+B)*(1+d+log (1+L)+A)
  have hA : 0≤A := by dsimp [A];positivity
  have hlog' := log_nonneg (by linarith : 1≤1+L)
  have hC : 0<C := by dsimp [C];positivity
  have hr : ((k:ℝ)/n)^lookBeta≤1 := rpow_le_one (by positivity)
    ((div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hkn)) lookBeta_pos.le
  have hcost : 2*(200000000000000*cutoffCost η 2 k n)≤C := by
    have h₁ := mul_le_mul_of_nonneg_left hr (sqrt_nonneg 2)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hA
    have hs : sqrt 2≤2 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
    have h₃ := mul_le_mul_of_nonneg_right hs hA
    have hlog₂ : log 200≤200 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200)).trans (by norm_num)
    change 2*(200000000000000*(1+log (k:ℝ)+2+sqrt 2*((k:ℝ)/n)^lookBeta*A))≤_
    dsimp only [C]
    nlinarith only [hlog,hspan,h₂,h₃,hlog₂,hlog',hA,hB,Nat.cast_nonneg d (α := ℝ),
      mul_nonneg hB (Nat.cast_nonneg d),mul_nonneg hB hlog',mul_nonneg hB hA]
  have hval : (∫ w,(S w)^(2:ℝ) ∂P)^((2:ℝ)⁻¹)≤C/2 := by linarith only [hcost,hnorm]
  have hI := (rpow_inv_le_iff_of_pos (integral_nonneg fun w ↦ rpow_nonneg (h₀ w) 2)
    (by positivity : 0≤C/2) (by norm_num : (0:ℝ)<2)).mp hval
  simp only [rpow_two] at hI
  have hmark := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun w ↦ sq_nonneg (S w)) hsI ((L/2)^2)).trans hI
  have hsub : {w | L/2<S w}⊆{w | (L/2)^2≤S w^2} := fun w hw ↦ pow_le_pow_left₀
    (by positivity : 0≤L/2) (le_of_lt (show L/2<S w from hw)) 2
  refine (measureReal_mono (μ := P) hsub).trans ?_
  change _≤(C/L)^2
  rw [div_pow C L,le_div_iff₀ (sq_pos_of_pos hL)]
  linarith only [hmark]

end LastIterate.Refined
