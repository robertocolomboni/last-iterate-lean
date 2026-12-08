module
public import LastIterate.Exact.HarmonicUnits
/-! Fresh integration of the pathwise comparison. The predictor is fixed
at the old point, so its pairing with the noise has zero integral. -/
@[expose] public section
namespace LastIterate.Exact.EnvelopeData
open Set MeasureTheory Refinement
open scoped RealInnerProductSpace
noncomputable section
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E}
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {G η : ℝ}
variable (P : EnvelopeData H μ loss G) (hη : 0<η) (hc : Convex ℝ H)

theorem fixed_drift (x : H) (k : ℕ) :
    (∫ z,P.pot hη hc k (P.update hη x z) ∂μ)≤P.pot hη hc (k+1) x+η^2*G^2/(2*(2*k+1)) := by
  let m := ∫ z,P.gr hη x z ∂μ
  let e (z : Z) := η • (P.gr hη x z-m)
  let g (w : E) := η • (∫ z,P.gr hη w z ∂μ)
  let t := 2*((k:ℝ)+1)
  have ht : 2≤t := by dsimp [t]; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  let B := Condat.predictable (P.scaledObj hη hc) g (by linarith : 0<t) x
  let d := 2*(2*(k:ℝ)+1)
  have hd : 0<d := by dsimp [d]; positivity
  have hei : Integrable e μ := ((P.gr_integrable hη x).sub (integrable_const m)).smul η
  have he0 : ∫ z,e z ∂μ=0 := by
    dsimp only [e]; rw [integral_smul,integral_sub (P.gr_integrable hη x) (integrable_const m),integral_const,probReal_univ,one_smul]
    simp [m]
  have he2 : Integrable (fun z ↦ ‖e z‖^2) μ := by
    apply Integrable.of_bound (hei.norm.aestronglyMeasurable.pow 2) ((η*(G+‖m‖))^2)
    refine .of_forall fun z ↦ ?_
    change |‖e z‖^2|≤_
    rw [abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖η • (P.gr hη x z-m)‖≤_
    rw [norm_smul,Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (P.gr_bound hη x.2 z) le_rfl)) hη.le
  have hE : (∫ z,‖e z‖^2 ∂μ)≤η^2*G^2 := by
    simp only [e,norm_smul,Real.norm_of_nonneg hη.le,mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (P.variance_le hη x.2) (sq_nonneg _)
  have heq (z : Z) : (x:E)-(g x+e z)=(P.update hη x z:E) := by
    change (x:E)-(η • m+η • (P.gr hη x z-m))=_
    rw [smul_sub,show η • m+(η • P.gr hη x z-η • m)=η • P.gr hη x z by abel]; exact grad_step ..
  have hp := (Condat.condat_specialization (P.scaledObj hη hc) (P.condat_unitSmooth hη) ht).2
  have hpoint (z : Z) : P.pot hη hc k (P.update hη x z)≤
      (P.pot hη hc (k+1) x+⟪B,e z⟫)+‖e z‖^2/d := by
    have h := hp x (e z) ((heq z).symm ▸ (P.update hη x z).2)
    change Condat.potential _ (t-2) ((x:E)-(g x+e z))≤_ at h
    rw [heq,show t-2=2*(k:ℝ) by dsimp [t]; ring,show 2*(t-1)=d by dsimp [t,d]; ring] at h
    simpa only [pot,Nat.cast_succ] using h
  have hci : Integrable (fun z ↦ P.pot hη hc (k+1) x+⟪B,e z⟫) μ := (integrable_const _).add (hei.const_inner B)
  have h := integral_mono (P.fresh_pot_integrable hη hc k x) (hci.add (he2.div_const d)) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hci (he2.div_const d),integral_add (integrable_const _) (hei.const_inner B),
    integral_inner hei B,he0,inner_zero_right,integral_const,probReal_univ,one_smul,add_zero,integral_div] at h
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hE hd.le))

end
end LastIterate.Exact.EnvelopeData
