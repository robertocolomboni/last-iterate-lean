module
public import LastIterate.Exact.PopulationMoments
public import LastIterate.Exact.CondatPointwise

/-! Integrate the two-sided sample envelope remainder. Hilbert variance
gives the correct lower quadratic after taking expectations; this also
identifies the full ambient derivative without formally swapping limits. -/
@[expose] public section
namespace LastIterate.Exact.EnvelopeData
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E}
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {G η : ℝ}
variable (P : EnvelopeData H μ loss G)

theorem population_remainder (hη : 0<η) (x y : E) :
    let g (x : E) := ∫ z,P.gr hη x z ∂μ
    let M := populationRisk μ (P.env hη)
    η/2*‖g y-g x‖^2≤M y-M x-⟪g x,y-x⟫ ∧ M y-M x-⟪g x,y-x⟫≤‖y-x‖^2/(2*η) := by
  intro g M
  let T := fun z ↦ P.gr hη y z-P.gr hη x z
  let V := fun z ↦ P.env hη y z-P.env hη x z-⟪P.gr hη x z,y-x⟫
  have hT : Integrable T μ := (P.gr_integrable hη y).sub (P.gr_integrable hη x)
  have heT : ∫ z,T z ∂μ=g y-g x := integral_sub (P.gr_integrable hη y) (P.gr_integrable hη x)
  have hT₂ : Integrable (fun z ↦ ‖T z‖^2) μ := by
    apply Integrable.of_bound (hT.norm.aestronglyMeasurable.pow 2) ((η⁻¹*‖y-x‖)^2)
    exact .of_forall fun z ↦ by simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (P.gr_diff_le hη y x z) 2
  have hV : Integrable V μ := ((P.env_integrable hη y).sub (P.env_integrable hη x)).sub
    ((P.gr_integrable hη x).inner_const (y-x))
  have hEV : ∫ z,V z ∂μ=M y-M x-⟪g x,y-x⟫ := by
    have hi : Integrable (fun z ↦ P.env hη y z-P.env hη x z) μ := (P.env_integrable hη y).sub (P.env_integrable hη x)
    rw [show (∫ z,V z ∂μ)=_ from integral_sub hi ((P.gr_integrable hη x).inner_const (y-x)),
      integral_sub (P.env_integrable hη y) (P.env_integrable hη x),mean_inner (P.gr_integrable hη x)]
    rfl
  have hvar := integral_nonneg (μ:=μ) (fun z ↦ sq_nonneg ‖T z-∫ u,T u ∂μ‖)
  rw [centered_norm_sq hT hT₂,heT] at hvar
  have hlo := integral_mono (hT₂.const_mul (η/2)) hV
    (fun z ↦ (envelope_remainder (P.obj z) hη x y).1)
  have hup := integral_mono hV (integrable_const (‖y-x‖^2/(2*η))) (fun z ↦ (envelope_remainder (P.obj z) hη x y).2)
  rw [integral_const_mul,hEV] at hlo
  rw [hEV,integral_const,probReal_univ,one_smul] at hup
  exact ⟨(mul_le_mul_of_nonneg_left (sub_nonneg.mp hvar) (by positivity)).trans hlo,hup⟩

theorem population_hasGradientAt (hη : 0<η) (x : E) :
    HasGradientAt (populationRisk μ (P.env hη)) (∫ z,P.gr hη x z ∂μ) x := by
  apply hasGradient_of_remainder hη
  intro y
  have h := P.population_remainder hη x y
  exact ⟨(mul_nonneg (by positivity) (sq_nonneg _)).trans h.1,h.2⟩

theorem population_gr_lip (hη : 0<η) :
    LipschitzWith η⁻¹.toNNReal (fun x ↦ ∫ z,P.gr hη x z ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (P.gr_integrable hη x) (P.gr_integrable hη y),
    Real.coe_toNNReal _ (inv_pos.mpr hη).le]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ)
    (.of_forall (fun z ↦ P.gr_diff_le hη x y z))

theorem condat_unitSmooth (hη : 0<η) :
    Condat.UnitSmooth (fun x ↦ η*populationRisk μ (P.env hη) x) (fun x ↦ η • (∫ z,P.gr hη x z ∂μ)) := by
  constructor
  intro x y
  obtain ⟨hl,hu⟩ := P.population_remainder hη x y
  simp only [← smul_sub,norm_smul,Real.norm_of_nonneg hη.le,real_inner_smul_left,mul_pow]
  have hh := mul_le_mul_of_nonneg_left hl hη.le
  have hh' := mul_le_mul_of_nonneg_left hu hη.le
  have e := div_mul_cancel₀ (‖y-x‖^2) (show (2:ℝ)*η≠0 by positivity)
  constructor <;> nlinarith only [hh,hh',e]

end LastIterate.Exact.EnvelopeData
