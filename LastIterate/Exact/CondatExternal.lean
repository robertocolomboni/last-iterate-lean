module
public import LastIterate.Exact.CondatPointwise
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
@[expose] public section
namespace LastIterate.Exact.Condat
open Set
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {f : E → ℝ} {g : E → E}

omit [ProperSpace E] in
theorem UnitSmooth.lip (hf : UnitSmooth f g) : LipschitzWith 1 g := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  have h := (hf.model y x).1.trans (hf.model y x).2
  nlinarith only [h,norm_nonneg (x-y),norm_nonneg (g x-g y)]

theorem condat_specialization (o : ProxObjective H f) (hf : UnitSmooth f g) {t : ℝ} (ht : 2≤t) :
    (∃ K, LipschitzWith K (predictable o g (by linarith : 0<t))) ∧
    ∀ x e,x-(g x+e)∈H → potential o (t-2) (x-(g x+e))≤potential o t x+
      ⟪predictable o g (by linarith : 0<t) x,e⟫+‖e‖^2/(2*(t-1)) := by
  have hp : 0<t := by linarith
  refine ⟨?_,noisy_step o hf ht⟩
  have h := (hf.lip.comp (o.prox_and_residual_lipschitz hp).1).sub hf.lip
  exact ⟨_,(grad_lip o hp).neg.sub ((lipschitzWith_smul t⁻¹).comp h)⟩
end
end LastIterate.Exact.Condat
