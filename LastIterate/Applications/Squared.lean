module
public import LastIterate.Applications.ClassicalRuns
public import LastIterate.ProxExistence
public import Mathlib.Analysis.Calculus.Deriv.Pow
/-! The rank-one metric in constrained implicit least squares. The
quadratic identity is over the full vector space, not coordinatewise
clipping or ordinary Euclidean projection of the implicit step. -/
@[expose] public section
namespace LastIterate.Applications.Squared
open Set MeasureTheory ClassicalSteps
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def residual (u : E) (y : ℝ) (w : E) := ⟪u,w⟫-y
noncomputable def loss (u : E) (y : ℝ) (w : E) := (residual u y w)^2/2
noncomputable def grad (u : E) (y : ℝ) (w : E) := residual u y w • u
theorem difference (u w v : E) (y : ℝ) :
    loss u y v-loss u y w=⟪grad u y w,v-w⟫+⟪u,v-w⟫^2/2 := by
  simp only [loss,residual,grad,real_inner_smul_left,inner_sub_right];ring
theorem support {H : Set E} (u w : E) (y : ℝ) : RelativeSupport H (loss u y) w (grad u y w) := by
  intro v _;linarith only [difference u w v y,sq_nonneg ⟪u,v-w⟫]
theorem convex {H : Set E} (hc : Convex ℝ H) (u : E) (y : ℝ) : ConvexOn ℝ H (loss u y) := by
  refine ⟨hc,?_⟩;intro v hv w hw a b ha hb he
  let p := a•v+b•w
  have h₁ := mul_le_mul_of_nonneg_left (support (H:=H) u p y v hv) ha
  have h₂ := mul_le_mul_of_nonneg_left (support (H:=H) u p y w hw) hb
  simp only [inner_sub_right] at h₁ h₂
  have hh : ⟪grad u y p,p⟫=a*⟪grad u y p,v⟫+b*⟪grad u y p,w⟫ := by
    change ⟪grad u y p,a•v+b•w⟫=_
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  change loss u y p≤a*loss u y v+b*loss u y w
  nlinarith only [h₁,h₂,hh,congrArg (fun s : ℝ ↦ s*loss u y p) he,
    congrArg (fun s : ℝ ↦ s*⟪grad u y p,p⟫) he]
theorem slope_bound {u w : E} {y L S B : ℝ} (hu : ‖u‖≤L) (hw : ‖w‖≤S) (hy : |y|≤B) :
    ‖grad u y w‖≤L*(L*S+B) := by
  have hr : |residual u y w|≤L*S+B := (abs_sub ..).trans (add_le_add
    ((abs_real_inner_le_norm ..).trans (mul_le_mul hu hw (norm_nonneg w) ((norm_nonneg _).trans hu))) hy)
  rw [grad,norm_smul,Real.norm_eq_abs,mul_comm L]
  exact mul_le_mul hr hu (norm_nonneg u) ((abs_nonneg _).trans hr)
theorem lipschitz {H : Set E} {u : E} {y L S B : ℝ} (hu : ‖u‖≤L) (hw : ∀ w∈H,‖w‖≤S) (hy : |y|≤B) :
    ∀ v∈H,∀ w∈H,|loss u y v-loss u y w|≤L*(L*S+B)*‖v-w‖ := by
  have one (v) (hv : v∈H) (w) (hw' : w∈H) : loss u y v-loss u y w≤L*(L*S+B)*‖v-w‖ := by
    have hs := support (H:=H) u v y w hw'
    have hi := (abs_real_inner_le_norm (grad u y v) (w-v)).trans
      (mul_le_mul_of_nonneg_right (slope_bound hu (hw v hv) hy) (norm_nonneg _))
    rw [norm_sub_rev w v] at hi
    linarith only [hs,(abs_le.mp hi).1]
  intro v hv w hw';apply abs_le.mpr
  exact ⟨by have h:=one w hw' v hv;rw [norm_sub_rev w v] at h;linarith,one v hv w hw'⟩

noncomputable def implicitPoint (u x : E) (y η : ℝ) := x-(η/(1+η*‖u‖^2)*residual u y x)•u
noncomputable def metricSq (u a : E) (η : ℝ) := ‖a‖^2+η*⟪u,a⟫^2
theorem implicit_residual (u x : E) (y : ℝ) {η : ℝ} (hη : 0<η) :
    (1+η*‖u‖^2)*residual u y (implicitPoint u x y η)=residual u y x := by
  have hn : 0<1+η*‖u‖^2 := by positivity
  dsimp only [implicitPoint,residual]
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq];field_simp;ring
theorem stationarity (u x : E) (y : ℝ) {η : ℝ} (hη : 0<η) :
    implicitPoint u x y η-x=-(η•grad u y (implicitPoint u x y η)) := by
  let w := implicitPoint u x y η
  have hr := implicit_residual u x y hη
  have hn : 0<1+η*‖u‖^2 := by positivity
  have he : η/(1+η*‖u‖^2)*residual u y x=η*residual u y w := by
    rw [← hr];change η/(1+η*‖u‖^2)*((1+η*‖u‖^2)*residual u y w)=η*residual u y w
    field_simp
  change x-_•u-x=-(η•(residual u y w•u))
  rw [he,smul_smul];abel
theorem metric_identity (u x v : E) (y : ℝ) {η : ℝ} (hη : 0<η) :
    let w := implicitPoint u x y η
    (loss u y v+‖v-x‖^2/(2*η))-(loss u y w+‖w-x‖^2/(2*η))=metricSq u (v-w) η/(2*η) := by
  intro w
  have hp := norm_add_sq_real (v-w) (w-x)
  rw [show v-w+(w-x)=v-x by abel] at hp
  rw [show ⟪v-w,w-x⟫= -η*⟪grad u y w,v-w⟫ by
    rw [show w-x=-(η•grad u y w) from stationarity u x y hη,inner_neg_right,real_inner_smul_right,
      real_inner_comm (v-w)];ring] at hp
  have h := difference u w v y
  dsimp [metricSq]
  field_simp
  nlinarith only [hp,congrArg (fun z : ℝ ↦ (2*η)*z) h]
theorem metric_minimizer {H : Set E} (u x w : E) (y : ℝ) {η : ℝ} (hη : 0<η) :
    IsMinOn (fun v ↦ loss u y v+‖v-x‖^2/(2*η)) H w ↔
      IsMinOn (fun v ↦ metricSq u (v-implicitPoint u x y η) η) H w := by
  rw [isMinOn_iff,isMinOn_iff]
  have hi (v : E) := metric_identity u x v y hη
  constructor <;> intro h v hv
  · apply (div_le_div_iff_of_pos_right (by positivity : 0<2*η)).mp
    rw [← hi w,← hi v];exact sub_le_sub_right (h v hv) _
  · have hh := div_le_div_of_nonneg_right (h v hv) (by positivity : 0≤2*η)
    rw [← hi w,← hi v] at hh;linarith only [hh]
theorem metric_pos (u : E) {v : E} (hv : v≠0) {η : ℝ} (hη : 0≤η) : 0<metricSq u v η := by
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hv)) (mul_nonneg hη (sq_nonneg _))
theorem feasible_implicit {H : Set E} (u x : E) (y : ℝ) {η : ℝ} (hη : 0<η)
    (hw : implicitPoint u x y η∈H) : IsExactProx H (loss u y) η x (implicitPoint u x y η) := by
  refine ⟨hw,(metric_minimizer u x _ y hη).mpr (isMinOn_iff.mpr ?_)⟩; intro v _
  simp only [sub_self,metricSq,norm_zero,inner_zero_right,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,add_zero]
  positivity
theorem frechet_gradient (u w : E) (y : ℝ) :
    HasFDerivAt (loss u y) (innerSL ℝ (grad u y w)) w := by
  have lin : HasFDerivAt (innerSL ℝ u) (innerSL ℝ u) w := (innerSL ℝ u).hasFDerivAt
  have h := (lin.sub_const y).pow 2
  convert! h.const_mul (1/2:ℝ) using 1
  · funext v;dsimp [loss,residual];ring
  · ext v
    simp [grad,residual]
    ring
end LastIterate.Applications.Squared
