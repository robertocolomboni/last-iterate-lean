module

public import LastIterate.Tracking.DissPath
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Conditional-moment bookkeeping for a collection of deterministic windows
seen from an earlier history, and Jensen for the discounted pathwise sum. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem integrable_bounded_rpow {X : Ω → ℝ} (hX : Measurable X) (h₀ : ∀ ω, 0 ≤ X ω)
    {M p : ℝ} (hM : ∀ᵐ ω ∂P, X ω ≤ M) (hp : 0 ≤ p) : Integrable (fun ω ↦ (X ω)^p) P := by
  apply (integrable_const (M^p)).mono' (hX.pow_const p).aestronglyMeasurable
  filter_upwards [hM] with ω hω
  rw [Real.norm_of_nonneg (rpow_nonneg (h₀ ω) _)]
  exact rpow_le_rpow (h₀ ω) hω hp

omit [IsProbabilityMeasure P] in
/-- If nonnegative Y_i obey the same conditional pth-moment bound, so does
any dominated subprobability-weighted sum. Weights and summation are finite.
The bound on the pth moment of X is a conclusion, not a hypothesis. -/
theorem condExp_weighted_domination {ι : Type*} {p C : ℝ} (hp : 1 ≤ p)
    (hC : 0 ≤ C) (t : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i)
    (hw₁ : ∑ i ∈ t, w i ≤ 1) (Y : ι → Ω → ℝ) (hpos : ∀ i ∈ t, ∀ ω, 0 ≤ Y i ω)
    (hint : ∀ i ∈ t, Integrable (fun ω ↦ (Y i ω)^p) P)
    (hcond : ∀ i ∈ t, P[fun ω ↦ (Y i ω)^p | m] ≤ᵐ[P] fun _ ↦ C)
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    (hle : ∀ᵐ ω ∂P, X ω ≤ ∑ i ∈ t, w i * Y i ω) :
    P[fun ω ↦ (X ω)^p | m] ≤ᵐ[P] fun _ ↦ C := by
  let Z (i : ι) := w i • fun ω ↦ (Y i ω)^p
  have hZi (i) (hi : i ∈ t) : Integrable (Z i) P := (hint i hi).smul (w i)
  have hsumI := integrable_finsetSum' t hZi
  have hp' : 0 < p := by linarith
  have hpow : (fun ω ↦ (X ω)^p) ≤ᵐ[P] ∑ i ∈ t, Z i := by
    filter_upwards [hle] with ω hω
    have hj := (convexOn_rpow hp).map_add_sum_le (t := t) (p := fun i ↦ Y i ω)
      (q := (0:ℝ)) hw (v := 1-∑ i ∈ t, w i) (by ring) (fun i hi ↦ hpos i hi ω)
      (sub_nonneg.mpr hw₁) (by simp)
    exact (rpow_le_rpow (hX₀ ω) hω hp'.le).trans (by
      simpa only [smul_eq_mul, mul_zero, zero_add, zero_rpow hp'.ne', Z, Pi.smul_apply,
        Finset.sum_apply] using hj)
  have hXi : Integrable (fun ω ↦ (X ω)^p) P := hsumI.mono' (hX.pow_const p).aestronglyMeasurable
    (hpow.mono fun ω hh ↦ by simpa only [Real.norm_of_nonneg (rpow_nonneg (hX₀ ω) p)] using hh)
  have hZ (i) (hi : i ∈ t) : P[Z i | m] ≤ᵐ[P] fun _ ↦ w i*C := by
    filter_upwards [condExp_smul (μ := P) (w i) (fun ω ↦ (Y i ω)^p) m,
      hcond i hi] with ω h₁ h₂
    exact h₁.trans_le (mul_le_mul_of_nonneg_left h₂ (hw i hi))
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ t, P[Z i | m] ω ≤ w i*C :=
    (Finset.eventually_all _).mpr hZ
  filter_upwards [condExp_mono (m := m) hXi hsumI hpow, condExp_finsetSum hZi m, hall]
    with ω h₁ h₂ h₃
  rw [h₂, Finset.sum_apply] at h₁
  refine h₁.trans ((Finset.sum_le_sum h₃).trans ?_)
  rw [← Finset.sum_mul]
  simpa using mul_le_mul_of_nonneg_right hw₁ hC

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- The pth moment of *normalized* tracking on a later window is uniformly
bounded even after conditioning on the earlier history at s. -/
theorem FiniteSampleRun.scaled_tracking_cond_moment
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {v : ℝ} (hv : 2 ≤ v)
    {s u k : ℕ} (hs : s ≤ u) (hk : 0 < k) (hn : u+k ≤ n) :
    let T := scaledTracking o hη W u k
    (∀ ω, 0 ≤ T ω) ∧ Measurable T ∧ Integrable (fun ω ↦ (T ω)^v) P ∧
      P[fun ω ↦ (T ω)^v | run.filtration s] ≤ᵐ[P] fun _ ↦ (32*sqrt v)^v := by
  intro T
  let d := η*sqrt k
  have hd : 0 < d := mul_pos hη (sqrt_pos.mpr (Nat.cast_pos.mpr hk))
  have h₀ (ω) : 0 ≤ T ω :=
    div_nonneg ((trackingError_ge_iff o hη W _ _ _ _).mpr ⟨0,Nat.zero_le _,norm_nonneg _⟩) hd.le
  have he (a : ℝ) : {ω | a ≤ T ω} = trackingEvent o hη W u k a := by
    ext ω
    change a ≤ trackingError o hη W u k ω / d ↔ _
    rw [le_div_iff₀ hd]
    simpa only [d, ← mul_assoc, trackingEvent, Set.mem_ofPred_eq] using
      trackingError_ge_iff o hη W u k ω (a*η*sqrt k)
  have hT : Measurable T := measurable_of_Ici (fun a ↦ by
    change MeasurableSet {ω | a ≤ T ω}
    rw [he]
    exact run.trackingEvent_measurable o hη a hn)
  have hcap : ∀ᵐ ω ∂P, T ω ≤ 2*k*η/d := (run.tracking_error_cap p o hη).mono fun ω hω ↦
    div_le_div_of_nonneg_right (hω u k hn) hd.le
  have hi := integrable_bounded_rpow hT h₀ hcap (show 0 ≤ v by linarith)
  have hh := condExp_moment_of_tracking_tail (run.filtration.le u) hT h₀ hcap (fun a ha ↦ by
    rw [he]
    exact run.tracking_fixed_window p o hη ha hk hn) hv
  have hc := condExp_mono (m := run.filtration s) integrable_condExp (integrable_const _) hh
  refine ⟨h₀,hT,hi,?_⟩
  rw [condExp_const (run.filtration.le s)] at hc
  exact (condExp_condExp_of_le (μ := P) (run.filtration.mono hs) (run.filtration.le u)).symm.le.trans hc

end LastIterate
