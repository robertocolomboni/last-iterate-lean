module

public import LastIterate.Signs.DateSamples

/-! # The simultaneous null directions and finite support normalization -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q N : ℕ} {μ : Measure (RowVector q)} [IsProbabilityMeasure μ]

/-- For a centered law, a real finite upper support is nonnegative, and if
it is zero then the score vanishes almost surely. The bottom extended value
cannot be an essential supremum of real scores on a probability space. -/
theorem finite_projection_support (hi : Integrable id μ) (hc : (∫ x, x ∂μ)=0)
    (v : RowVector q) (hb : projectionEssSup μ v < ⊤) :
    ∃ b : ℝ, projectionEssSup μ v = b ∧ 0 ≤ b ∧ (∀ᵐ x ∂μ, ⟪v,x⟫ ≤ b) ∧
      (b = 0 → projectedMoment μ v 1 = 0) := by
  let B := projectionEssSup μ v
  have he : ∀ᵐ x ∂μ, (⟪v,x⟫ : ℝ) ≤ (B : EReal) := ae_le_essSup (f := fun x : RowVector q ↦ (⟪v,x⟫:EReal))
  have hbot : B ≠ ⊥ := by
    obtain ⟨x,hx⟩ := he.exists
    exact (lt_of_lt_of_le (EReal.bot_lt_coe _) hx).ne'
  have hcoe : (B.toReal:EReal) = B := EReal.coe_toReal hb.ne hbot
  have hcap : ∀ᵐ x ∂μ, ⟪v,x⟫ ≤ B.toReal := by
    filter_upwards [he] with x hx
    exact EReal.coe_le_coe_iff.mp (hx.trans_eq hcoe.symm)
  have hint : Integrable (fun x : RowVector q ↦ ⟪v,x⟫) μ := (innerSL ℝ v).integrable_comp hi
  have hmean : (∫ x, ⟪v,x⟫ ∂μ)=0 := by simpa only [id_eq,hc,map_zero,innerSL_apply_apply] using (innerSL ℝ v).integral_comp_comm hi
  have h0 := integral_mono_ae hint (integrable_const B.toReal) hcap
  rw [hmean] at h0
  refine ⟨B.toReal,hcoe.symm,by simpa using h0,hcap,?_⟩
  intro hz
  rw [projectedMoment_one]
  calc
    _ = ∫ x : RowVector q, -⟪v,x⟫ ∂μ := integral_congr_ae (hcap.mono (fun _ h ↦ abs_of_nonpos (h.trans_eq hz)))
    _ = _ := by rw [integral_neg,hmean,neg_zero]

omit [IsProbabilityMeasure P] in
/-- All zero-mass projections vanish on one event, simultaneously for every
observation in the original finite supply. This is the role of the
orthogonal complement of the effective linear span in the paper. -/
theorem null_directions_simultaneous {X : Fin N → Ω → RowVector q}
    (hl : ∀ i, HasLaw (X i) μ P) (hi : Integrable id μ) :
    ∀ᵐ ω ∂P, ∀ v : RowVector q, projectedMoment μ v 1 = 0 → ∀ i, ⟪v,X i ω⟫ = 0 := by
  let C (j : Fin q) := EuclideanSpace.proj (𝕜 := ℝ) j
  have hdot (v x : RowVector q) : ∑ j, v j*C j x = ⟪v,x⟫ := by
    change (∑ j, v j*x j) = _
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  have hrow (i : Fin N) : ∀ᵐ ω ∂P, ∀ v : RowVector q, projectedMoment μ v 1=0 → ⟪v,X i ω⟫=0 := by
    obtain ⟨Z,_,_,_,_,hZ⟩ := normalized_linear_envelope (fun j ω ↦ C j (X i ω))
      (fun j ↦ (C j).integrable_comp ((hl i).integrable hi))
    filter_upwards [hZ] with ω hw
    intro v hn
    have hz := hw (fun j ↦ v j)
    simp_rw [hdot] at hz
    have hm : (∫ s, |⟪v,X i s⟫| ∂P) = projectedMoment μ v 1 := by
      rw [projectedMoment_one]
      exact (hl i).integral_comp (continuous_abs.measurable.comp
        (innerSL ℝ v).continuous.measurable).aestronglyMeasurable
    rw [hm,hn,zero_mul] at hz
    exact abs_nonpos_iff.mp hz
  filter_upwards [ae_all_iff.mpr hrow] with ω hw
  exact fun v hv i ↦ hw i v hv

end LastIterate.Signs
