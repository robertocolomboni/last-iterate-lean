module
public import LastIterate.Refinement.Moreau
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Module

/-! The constrained envelope on the entire ambient Hilbert space. Its
support and upper quadratic both use the actual (unique) prox point. -/
@[expose] public section
namespace LastIterate.Exact
open Set Real Filter Refinement
open scoped RealInnerProductSpace Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ} {η : ℝ}

def grad (o : ProxObjective H F) (hη : 0<η) (x : E) := η⁻¹ • (x-o.prox η hη x)

theorem grad_step (o : ProxObjective H F) (hη : 0<η) (x : E) :
    x-η • grad o hη x=o.prox η hη x := by simp [grad,smul_smul,hη.ne']

theorem grad_lip (o : ProxObjective H F) (hη : 0<η) :
    LipschitzWith (η⁻¹.toNNReal) (grad o hη) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (o.prox_and_residual_lipschitz hη).2.dist_le_mul x y
  simp only [grad,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hη),Real.coe_toNNReal _ (inv_pos.mpr hη).le]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hη).le
  simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using h

theorem envelope_remainder (o : ProxObjective H F) (hη : 0<η) (x y : E) :
    let r := moreau o η hη y-moreau o η hη x-⟪grad o hη x,y-x⟫
    η/2*‖grad o hη y-grad o hη x‖^2≤r ∧ r≤‖y-x‖^2/(2*η) := by
  let p := o.prox η hη x
  let q := o.prox η hη y
  let b := x-p
  let s := y-x
  let v := q-p
  have hs := o.prox_support hη x q (o.prox_spec hη y).1
  change F p+⟪η⁻¹ • b,v⟫≤F q at hs
  rw [real_inner_smul_left] at hs
  have hs' := mul_le_mul_of_nonneg_left hs hη.le
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hη.ne',one_mul] at hs'
  have ht := moreau_test o hη y (o.prox_spec hη x).1
  have hyq : y-q=b+(s-v) := by dsimp [s,b,v]; abel
  have hyp : y-p=b+s := by dsimp [s,b]; abel
  have hd : ‖grad o hη y-grad o hη x‖^2=η⁻¹^2*‖s-v‖^2 := by
    change ‖η⁻¹ • (y-q)-η⁻¹ • b‖^2=_
    rw [← smul_sub,hyq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hη),mul_pow]
  have hrx : moreau o η hη x=F p+‖b‖^2/(2*η) := by rw [moreau,o.proxDisplacement_eq hη]
  have hry : moreau o η hη y=F q+‖y-q‖^2/(2*η) := by rw [moreau,o.proxDisplacement_eq hη]
  rw [hry,show o.prox η hη x=p from rfl,hyp,hyq,norm_add_sq_real,norm_add_sq_real,
    inner_sub_right] at ht
  change _≤moreau o η hη y-moreau o η hη x-⟪η⁻¹ • b,s⟫ ∧
    moreau o η hη y-moreau o η hη x-⟪η⁻¹ • b,s⟫≤_
  rw [hd,hrx,hry,hyq,norm_add_sq_real,inner_sub_right,real_inner_smul_left]
  change _≤_ ∧ _≤‖s‖^2/(2*η)
  constructor <;> field_simp at ht ⊢ <;> nlinarith only [hs',ht]

theorem hasGradient_of_remainder {f : E → ℝ} {g : E} {x : E} (hη : 0<η)
    (h : ∀ y,0≤f y-f x-⟪g,y-x⟫ ∧ f y-f x-⟪g,y-x⟫≤‖y-x‖^2/(2*η)) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_tendsto]
  have hlim : Tendsto (fun y : E ↦ ‖y-x‖/(2*η)) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E ↦ ‖y-x‖/(2*η)) := by fun_prop
    simpa using (hc.continuousAt (x:=x)).tendsto
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) (fun y ↦ ?_) hlim
  obtain ⟨hl,hu⟩ := h y
  rw [Real.norm_eq_abs,abs_of_nonneg hl]
  by_cases he : y=x
  · simp [he]
  · have hp : 0<‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    exact (mul_le_mul_of_nonneg_left hu (inv_pos.mpr hp).le).trans_eq (by field_simp)

theorem envelope_hasGradientAt (o : ProxObjective H F) (hη : 0<η) (x : E) :
    HasGradientAt (moreau o η hη) (grad o hη x) x := by
  apply hasGradient_of_remainder hη
  intro y
  obtain ⟨hl,hu⟩ := envelope_remainder o hη x y
  exact ⟨(mul_nonneg (by linarith) (sq_nonneg _)).trans hl,hu⟩

theorem envelope_support (o : ProxObjective H F) (hη : 0<η) (x y : E) :
    moreau o η hη x+⟪grad o hη x,y-x⟫≤moreau o η hη y := by
  have h := (envelope_remainder o hη x y).1
  linarith only [h,mul_nonneg (by linarith : 0≤η/2) (sq_nonneg ‖grad o hη y-grad o hη x‖)]

theorem envelope_convex (o : ProxObjective H F) (hη : 0<η) : ConvexOn ℝ univ (moreau o η hη) := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z := a • x+b • y
  let g := grad o hη z
  have he : a*⟪g,x-z⟫+b*⟪g,y-z⟫=0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right]
    have hv : a • (x-z)+b • (y-z)=0 := by
      rw [smul_sub,smul_sub,show (a • x-a • z)+(b • y-b • z)=(a • x+b • y)-(a+b) • z by rw [add_smul]; abel,hab,one_smul,sub_self]
    rw [hv,inner_zero_right]
  change moreau o η hη z≤a*moreau o η hη x+b*moreau o η hη y
  have hx := mul_le_mul_of_nonneg_left (envelope_support o hη z x) ha
  have hy := mul_le_mul_of_nonneg_left (envelope_support o hη z y) hb
  change a*⟪grad o hη z,x-z⟫+b*⟪grad o hη z,y-z⟫=0 at he
  nlinarith only [hx,hy,he,congrArg (fun r : ℝ ↦ r*moreau o η hη z) hab]

end
end LastIterate.Exact
