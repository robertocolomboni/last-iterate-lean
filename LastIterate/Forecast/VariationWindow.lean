module

public import LastIterate.Forecast.Measurability

/-! Fixed-start conditional variation bound retaining the initial residual. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.variation_residual_window
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {s j N : ℕ}
    (hj : 0 < j) (hjN : j ≤ N) (hn : s+N ≤ n) {v : ℝ} (hv : 2 ≤ v) :
    P[fun w ↦ (forecastVariation o hη W (s+N) s (N-j) w)^v | run.filtration s] ≤ᵐ[P] fun w ↦
      (5000000000*(1+log ((N:ℝ)/j)+v+sqrt v*scaledResidual o η N (W s w)))^v := by
  obtain ⟨L,_,hlen,hvalid,hpath⟩ := forecast_variation_path o hη W s hj hjN
  obtain ⟨hreg,hS₀,_,hSi,_,hSm⟩ := run.variation_block_data p o hη hn hv hvalid
  let e := variationBlockError o hη W s j N
  let S := fun w ↦ ∑ i ∈ Finset.range L, (e i w)^2
  let R := fun w ↦ scaledResidual o η N (W s w)
  let Y := fun (i : ℕ) ↦ if i<L then fun w ↦ R w*e i w else S
  let a := fun (i : ℕ) ↦ if i<L then 6144*(1/2:ℝ)^i else 6144*514
  let B := fun w ↦ 1024*((L:ℝ)+v)+R w*(32*sqrt v)
  have hv' : 0 < v := by linarith
  have hN := hj.trans_le hjN
  have ht := mul_pos (Nat.cast_pos.mpr hN : 0 < (N:ℝ)) hη
  have hR₀ (w) : 0 ≤ R w := by dsimp [R,scaledResidual];rw [o.proxDisplacement_eq ht];positivity
  have hRcap w : R w ≤ N*η/(η*sqrt N) :=
    div_le_div_of_nonneg_right (p.residual_cap_one o ht (W s w)) (by positivity)
  have hRm : Measurable[run.filtration s] R :=
    (((o.proxDisplacement_lipschitz ht).continuous.measurable.comp
      (measurable_subtype_coe.comp (run.adapted s (by omega)))).div_const _)
  have hB₀ w : 0 ≤ B w := by dsimp [B];positivity [hR₀ w]
  let good := fun T : Ω → ℝ ↦ (∀ w,0≤T w) ∧ Integrable (fun w ↦ (T w)^v) P ∧
    P[fun w ↦ (T w)^v | run.filtration s] ≤ᵐ[P] fun w ↦ (B w)^v
  have hY i : good (Y i) := by
    by_cases hi : i<L
    · obtain ⟨hz,hm,hcap,_,hc⟩ := hreg i hi
      obtain ⟨hI,hE⟩ := condExp_past_scaled_moment (run.filtration.le s) hRm hm hR₀ hz hRcap hcap
        (by positivity) hv'.le hc
      simp only [Y,ite_eq_left hi]
      refine ⟨fun w ↦ mul_nonneg (hR₀ w) (hz w),hI,hE.trans (Filter.Eventually.of_forall fun w ↦ ?_)⟩
      exact rpow_le_rpow (mul_nonneg (hR₀ w) (by positivity))
        (le_add_of_nonneg_left (by positivity)) hv'.le
    · simp only [Y,ite_eq_right hi]
      refine ⟨hS₀,hSi,hSm.trans (Filter.Eventually.of_forall fun w ↦ ?_)⟩
      exact rpow_le_rpow (by positivity) (le_add_of_nonneg_right (mul_nonneg (hR₀ w) (by positivity))) hv'.le
  have ha i : 0≤a i := by dsimp [a];split <;> positivity
  have has : ∑ i ∈ Finset.range (L+1), a i ≤ 4000000 := by
    rw [Finset.sum_range_succ, show a L = 6144*514 by simp [a]]
    have he : ∑ i ∈ Finset.range L, a i = ∑ i ∈ Finset.range L, 6144*(1/2:ℝ)^i :=
      Finset.sum_congr rfl (fun i hi ↦ by simp [a,Finset.mem_range.mp hi])
    rw [he,← Finset.mul_sum]
    have hg (r : ℕ) : ∑ i ∈ Finset.range r, (1/2:ℝ)^i + 2*(1/2:ℝ)^r = 2 := by
      induction r with
      | zero => norm_num
      | succ r ih => rw [Finset.sum_range_succ,pow_succ];linarith only [ih]
    linarith only [hg L,show 0 ≤ (1/2:ℝ)^L by positivity]
  have hd w : forecastVariation o hη W (s+N) s (N-j) w ≤
      ∑ i ∈ Finset.range (L+1), a i*Y i w := by
    refine (hpath w).trans_eq ?_
    rw [Finset.sum_range_succ, show a L=6144*514 by simp [a],show Y L=S by simp [Y]]
    have he : ∑ i ∈ Finset.range L, a i*Y i w =
        (6144*R w)*∑ i ∈ Finset.range L, (1/2:ℝ)^i*e i w := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [a,Y,Finset.mem_range.mp hi]
      ring
    rw [he]
    change 6144*(514*S w+R w*_)=_+_*S w
    ring
  have hmono := condExp_weighted_random_majorant (by linarith : 1≤v) (by norm_num : (0:ℝ)<4000000)
    (Finset.range (L+1)) a (fun i _ ↦ ha i) has Y (fun i _ ↦ (hY i).1) (fun i _ ↦ (hY i).2.1) B hB₀
    (fun i _ ↦ (hY i).2.2) (run.forecastVariation_measurable p o hη (s+N) (by omega))
    (forecastVariation_nonneg o hη W (s+N) s (N-j)) (Filter.Eventually.of_forall hd)
  have hlog : 0 ≤ log ((N:ℝ)/j) := log_nonneg ((one_le_div (Nat.cast_pos.mpr hj)).mpr (Nat.cast_le.mpr hjN))
  have h128 : 1 ≤ log (128:ℝ) := by
    rw [show (128:ℝ) = 2^(7:ℕ) by norm_num,log_pow]
    have hh := one_sub_inv_le_log_of_pos (by norm_num : 0<(2:ℝ))
    norm_num at hh ⊢
    linarith
  have hl : (L:ℝ) ≤ 1+log ((N:ℝ)/j) := hlen.trans
    (add_le_add_right (div_le_self hlog h128) 1)
  filter_upwards [hmono] with w hw
  refine hw.trans (rpow_le_rpow (mul_nonneg (by norm_num) (hB₀ w)) ?_ hv'.le)
  change 4000000*(1024*((L:ℝ)+v)+R w*(32*sqrt v)) ≤ 5000000000*(1+log ((N:ℝ)/j)+v+sqrt v*R w)
  nlinarith only [hl,hlog,hv'.le,mul_nonneg (hR₀ w) (sqrt_nonneg v)]

end LastIterate
