module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Scalar escape for the sharpness paragraph following `sign:theorem` -/
public section
namespace LastIterate.Signs

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ProbabilityTheory ENNReal

/-- A centered, genuinely nonconstant scalar iid walk escapes `[-1,1]` in
probability. Apply the scalar central limit theorem, then Slutsky with the
deterministic `1 / √n` and portmanteau on the open positive half-line. -/
theorem iid_sum_abs_gt_one_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hI : iIndepFun X P) (hL : ∀ n, IdentDistrib (X n) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (h0 : P[X 0] = 0) (hv : 0 < Var[X 0; P]) :
    Tendsto (fun n ↦ P.real {ω | 1 < |∑ i ∈ Finset.range n, X i ω|}) atTop (𝓝 1) := by
  let ν := gaussianReal 0 Var[X 0; P].toNNReal
  let : NullSingletonClass ν := nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hv).ne'
  have hν : HasLaw id ν ν := (MeasurePreserving.id ν).hasLaw
  let U (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω
  have hclt : TendstoInDistribution U atTop id (fun _ ↦ P) ν := by
    simpa [U,h0] using tendstoInDistribution_inv_sqrt_mul_sum_sub hν h2 hI hL
  have hscale : Tendsto (fun n : ℕ ↦ -(Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).neg
  let B (n : ℕ) (_ω : Ω) := -(Real.sqrt n)⁻¹
  have hB : TendstoInMeasure P B atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ hscale)
  let W (n : ℕ) := (abs ∘ U n) + B n
  let V := fun w : ℝ ↦ |w| + 0
  have hW : TendstoInDistribution W atTop V (fun _ ↦ P) ν :=
    (hclt.continuous_comp continuous_abs).add_of_tendstoInMeasure_const hB (fun _ ↦ aemeasurable_const)
  have hmV : Measurable V := by dsimp [V]; fun_prop
  have hbd : ν.map V (frontier (Ioi (0:ℝ))) = 0 := by
    rw [frontier_Ioi, Measure.map_apply hmV (measurableSet_singleton _)]
    have hpre : V ⁻¹' {(0:ℝ)} = {0} := by ext x; simp [V]
    simp [hpre]
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hbd
  have hlimV : ν.map V (Ioi 0) = 1 := by
    rw [Measure.map_apply hmV measurableSet_Ioi]
    have hpre : V ⁻¹' Ioi 0 = {(0:ℝ)}ᶜ := by ext x; simp [V]
    rw [hpre, prob_compl_eq_one_iff (measurableSet_singleton _), measure_singleton]
  have hF : Tendsto (fun n ↦ P.map (W n) (Ioi 0)) atTop (𝓝 1) := hlimV ▸ hlim
  have hR := (ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞) ≠ ⊤)).comp hF
  simp only [ENNReal.toReal_one,Function.comp_def] at hR
  apply hR.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable n) measurableSet_Ioi]
  congr 1
  congr 1
  ext ω
  have hs : 0 < (Real.sqrt n)⁻¹ := by positivity
  simp only [W, Pi.add_apply, Function.comp_apply, U, B, abs_mul, abs_of_pos hs,
    mem_preimage, mem_Ioi, mem_ofPred_eq]
  constructor <;> intro h <;> nlinarith

end LastIterate.Signs
