module
public import LastIterate.ProximalOrbit
public import LastIterate.OneStep
import Mathlib.Tactic.Module

/-! Both classical updates are the extreme cases of the paper's
intermediate-model condition, with no ambient extension or interior-point
assumption. Projection here is actual minimization over the original H. -/
@[expose] public section
namespace LastIterate.ClassicalSteps
open Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Set E} {x w g : E} {f M : E → ℝ} {η G : ℝ}
noncomputable def plane (f : E → ℝ) (x g v : E) := f x+⟪g,v-x⟫
theorem plane_convex (hH : Convex ℝ H) : ConvexOn ℝ H (plane f x g) := by
  refine ⟨hH,?_⟩;intro v _ y _ s t _ _ he
  dsimp [plane]; rw [show s•v+t•y-x=s•(v-x)+t•(y-x) by
    calc s•v+t•y-x = s•v+t•y-(s+t)•x := by rw [he,one_smul]
         _ = _ := by module]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  nlinarith only [congrArg (fun a : ℝ ↦ a*f x) he]
theorem sandwich (hg : ‖g‖≤G) (hmin : ∀ v∈H,plane f x g v≤M v ∧ M v≤f v) :
    ∀ v∈H,f x-G*‖v-x‖≤M v ∧ M v≤f v := by
  intro v hv; have h := (abs_real_inner_le_norm g (v-x)).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  refine ⟨?_,(hmin v hv).2⟩
  have h₁ := (hmin v hv).1
  dsimp [plane] at h₁; linarith only [h₁,(abs_le.mp h).1]
theorem exact_model (hx : x∈H) (hw : w∈H) (hc : ConvexOn ℝ H f)
    (hl : ∀ v∈H, |f x-f v|≤G*‖v-x‖)
    (h : IsMinOn (fun v ↦ f v+‖v-x‖^2/(2*η)) H w) :
    ProximalModelStep H η G x w f f := by
  refine ⟨hx,hw,hc,h,?_⟩; intro v hv; exact ⟨by linarith only [(le_abs_self _).trans (hl v hv)],le_rfl⟩
theorem squared_translate (v x g : E) (η : ℝ) :
    ‖v-(x-η•g)‖^2=‖v-x‖^2+2*η*⟪g,v-x⟫+η^2*‖g‖^2 := by
  rw [show v-(x-η•g)=v-x+η•g by abel,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm (v-x) g,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]; ring
theorem projected_iff (hη : 0<η) :
    IsMinOn (fun v ↦ ‖v-(x-η•g)‖^2) H w ↔
      IsMinOn (fun v ↦ plane f x g v+‖v-x‖^2/(2*η)) H w := by
  have hd : 0<2*η := by positivity
  simp only [isMinOn_iff, squared_translate,plane]
  constructor
  · intro h v hv
    apply (mul_le_mul_iff_of_pos_right hd).mp
    simp only [add_mul,div_mul_cancel₀ _ hd.ne']; linarith only [h v hv]
  · intro h v hv
    have hh := mul_le_mul_of_nonneg_right (h v hv) hd.le
    simp only [add_mul,div_mul_cancel₀ _ hd.ne'] at hh; linarith only [hh]
theorem projected_model (hη : 0<η) (hc : Convex ℝ H) (hx : x∈H) (hw : w∈H) (hg : ‖g‖≤G)
    (hs : RelativeSupport H f x g) (hp : IsMinOn (fun v ↦ ‖v-(x-η•g)‖^2) H w) :
    ProximalModelStep H η G x w (plane f x g) f :=
  ⟨hx,hw,plane_convex hc,(projected_iff hη).mp hp,sandwich hg (fun v hv ↦ ⟨le_rfl,hs v hv⟩)⟩
end LastIterate.ClassicalSteps
