module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Condat–Richtárik, arXiv:2611.32428v1, Appendix A. The application
has L gamma = 1; multiplying the objective and gradients by gamma puts
gamma=L=1. The sampled update is already feasible, so its normal s_q=0.
All four squares of (114), including the zero coefficient at t=2, are
retained. This algebra is kernel-checked, not a cited postulate. -/
@[expose] public section
namespace LastIterate.Exact.Condat
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable section

def quadratic (t : ℝ) (a b A B : E) : ℝ :=
  t/2*‖a‖^2-t/(t-1)*⟪a,b⟫+(t-1)⁻¹*‖b‖^2+(t-1)⁻¹*⟪a-b,B⟫+
  1/2*‖A‖^2-t⁻¹*⟪A,B⟫+t⁻¹*‖B‖^2

def remainderSquares (t : ℝ) (a b A B e : E) : ℝ :=
  t/2*‖a-(t-1)⁻¹ • (b-t⁻¹ • (B+e))‖^2+
  1/2*‖A-t⁻¹ • B-t⁻¹ • e‖^2+
  (t-2)/(2*(t-1)^2)*‖b-B-e‖^2+
  t⁻¹*(1-t⁻¹)/2*‖B-(t-1)⁻¹ • e‖^2

set_option maxHeartbeats 4000000 in
theorem four_squares {t : ℝ} (ht : 2≤t) (a b A B e : E) :
    quadratic t a b A B+(t-1)⁻¹*⟪a-b,e⟫-t⁻¹*⟪A-B,e⟫+‖e‖^2/(2*(t-1))=
      remainderSquares t a b A B e := by
  have ht0 : t≠0 := by linarith
  have ht1 : t-1≠0 := by linarith
  simp only [quadratic,remainderSquares,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_right,real_inner_smul_right,real_inner_comm]
  field_simp
  ring

theorem squares_nonneg {t : ℝ} (ht : 2≤t) (a b A B e : E) : 0≤remainderSquares t a b A B e := by
  have h1 : 1≤t := by linarith
  have hθ : t⁻¹≤1 := (inv_le_one₀ (by linarith)).mpr h1
  have hc : 0≤t-2 := by linarith
  have hj : 0≤1-t⁻¹ := by linarith
  unfold remainderSquares; positivity

def smoothRes (fy fz : ℝ) (gz yz dg : E) := fy-fz-⟪gz,yz⟫-‖dg‖^2/2
def weights (t rpu rxu rpx npu nqu : ℝ) :=
  (1-t⁻¹)*rpu+t⁻¹*rxu+t⁻¹*rpx+(1-(t-1)⁻¹)*npu+(t-1)⁻¹*nqu

set_option maxHeartbeats 4000000 in
theorem weighted_identity {t : ℝ} (ht : 2≤t) (U a b A B e : E) (fp fu fx : ℝ) :
    let su := B+e-b
    let gu := U-su
    let gx := U+b-e
    let pu := b-U-t • a
    let xu := (t-1) • U+b
    let px := -t • (U+a)
    let qu := (t-2) • U
    let I := weights t (smoothRes fp fu gu pu A) (smoothRes fx fu gu xu B)
           (smoothRes fp fx gx px (A-B)) (-⟪su,pu⟫) (-⟪su,qu⟫)
    fp+t/2*‖U+a‖^2 + ⟪-(U+a)-t⁻¹ • (A-B),e⟫+‖e‖^2/(2*(t-1))-
      (fu+(t-2)/2*‖U‖^2) = I+remainderSquares t a b A B e := by
  have ht0 : t≠0 := by linarith
  have ht1 : t-1≠0 := by linarith
  dsimp only
  rw [← four_squares ht]
  simp only [quadratic,weights,smoothRes,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_right,inner_neg_left,
    real_inner_comm]
  field_simp
  ring

theorem weights_nonneg {t rpu rxu rpx npu nqu : ℝ} (ht : 2≤t)
    (hpu : 0≤rpu) (hxu : 0≤rxu) (hpx : 0≤rpx) (hu : 0≤npu) (hq : 0≤nqu) :
    0≤weights t rpu rxu rpx npu nqu := by
  have h0 : 0<t := by linarith
  have h1 : 0<t-1 := by linarith
  have hθ : 0≤1-t⁻¹ := sub_nonneg.mpr ((inv_le_one₀ h0).mpr (by linarith))
  have hh : 0≤1-(t-1)⁻¹ := sub_nonneg.mpr ((inv_le_one₀ h1).mpr (by linarith))
  unfold weights; positivity

end
end LastIterate.Exact.Condat
