module

public import LastIterate.AverageExpectation

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/

public section
namespace LastIterate.Normalization
open Set Real MeasureTheory
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Set E} {r G : ℝ}

@[expose] noncomputable def push (e : E) (r : ℝ) (x : E) : E := e+r • x
@[expose] noncomputable def pull (e : E) (r : ℝ) (x : E) : E := r⁻¹ • (x-e)
@[expose] noncomputable def domain (H : Set E) (e : E) (r : ℝ) : Set E := push e r ⁻¹' H
@[expose] noncomputable def scaledLoss (loss : E → Z → ℝ) (e : E) (r G : ℝ) (x : E) (z : Z) :=
  (loss (push e r x) z-loss e z)/(r*G)

theorem push_pull (e : E) (hr : 0<r) (x : E) : push e r (pull e r x)=x := by
  simp [push,pull,smul_smul,hr.ne']
theorem pull_push (e : E) (hr : 0<r) (x : E) : pull e r (push e r x)=x := by
  simp [pull,push,smul_smul,hr.ne']

@[expose] noncomputable def pushPoint (H : Set E) (e : E) (r : ℝ) (x : domain H e r) : H := ⟨push e r x,x.2⟩
@[expose] noncomputable def pullPoint (e : E) (hr : 0<r) (x : H) : domain H e r := ⟨pull e r x,by
  change push e r (pull e r x)∈H;rw [push_pull e hr];exact x.2⟩

theorem push_continuous (e : E) (r : ℝ) : Continuous (push e r) := continuous_const.add (continuous_const.smul continuous_id)
theorem pull_continuous (e : E) (r : ℝ) : Continuous (pull e r) := continuous_const.smul (continuous_id.sub continuous_const)
theorem normalized_closed (e : E) (r : ℝ) (hc : IsClosed H) : IsClosed (domain H e r) := hc.preimage (push_continuous ..)

theorem push_barycentric (e x y : E) (r a b : ℝ) (hab : a+b=1) :
    push e r (a • x+b • y)=a • push e r x+b • push e r y := by
  dsimp only [push]
  rw [smul_add,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    mul_comm r a,mul_comm r b,show a • e+(a*r) • x+(b • e+(b*r) • y)=
      (a+b) • e+((a*r) • x+(b*r) • y) by rw [add_smul];abel,hab,one_smul]

theorem normalized_convex (e : E) (r : ℝ) (hc : Convex ℝ H) : Convex ℝ (domain H e r) := by
  intro x hx y hy a b ha hb hab
  change push e r (a • x+b • y)∈H
  rw [push_barycentric _ _ _ _ _ _ hab]
  exact hc hx hy ha hb hab

theorem norm_push_sub (e : E) (hr : 0<r) (x y : E) : ‖push e r x-push e r y‖=r*‖x-y‖ := by
  rw [push,push,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

theorem normalized_diameter (e : E) (hr : 0<r) (hD : ∀ x∈H,∀ y∈H,‖x-y‖≤2*r) :
    ∀ x∈domain H e r,∀ y∈domain H e r,‖x-y‖≤2 := by
  intro x hx y hy
  have hd := hD _ hx _ hy
  rw [norm_push_sub e hr,mul_comm (2:ℝ) r] at hd
  exact (mul_le_mul_iff_right₀ hr).mp hd

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {μ : Measure Z} {loss : E → Z → ℝ}

theorem normalized_population (p : PopulationLossOn H μ loss G) (e : H) (hr : 0<r) (hG : 0<G)
    (hH : Convex ℝ H) : PopulationLossOn (domain H e r) μ (scaledLoss loss e r G) 1 := by
  let E₀ := domain H e r
  have hD := mul_pos hr hG
  have hp : Measurable (pushPoint H e r) :=
    ((push_continuous (e:E) r).comp continuous_subtype_val).measurable.subtype_mk
  have hme : Measurable (fun x : E₀ × Z ↦ loss (pushPoint H e r x.1) x.2) :=
    p.joint_measurable.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  have he : Measurable (fun x : E₀ × Z ↦ loss e x.2) :=
    p.joint_measurable.comp (measurable_const.prodMk measurable_snd)
  refine ⟨(hme.sub he).div_const _,fun z ↦ ⟨normalized_convex _ _ hH,?_⟩,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    have hconv := (p.sample_convex z).2 hx hy ha hb hab
    change (loss (push e r (a • x+b • y)) z-loss e z)/(r*G) ≤
      a*((loss (push e r x) z-loss e z)/(r*G))+b*((loss (push e r y) z-loss e z)/(r*G))
    rw [push_barycentric _ _ _ _ _ _ hab,show ∀ X Y : ℝ,a*(X/(r*G))+b*(Y/(r*G))=(a*X+b*Y)/(r*G) from fun X Y ↦ by ring]
    apply (div_le_div_iff_of_pos_right hD).mpr
    change loss (a • push (e:E) r x+b • push (e:E) r y) z≤a*loss (push e r x) z+b*loss (push e r y) z at hconv
    linarith only [hconv,congrArg (· * loss e z) hab]
  · intro x hx y hy z
    change |(loss (push e r x) z-loss e z)/(r*G)-(loss (push e r y) z-loss e z)/(r*G)|≤1*‖x-y‖
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hD,one_mul]
    apply (div_le_iff₀ hD).mpr
    have h := p.sample_lipschitz _ hx _ hy z
    rw [norm_push_sub (e:E) hr] at h
    linarith only [h]
  · refine ⟨0,by change push (e:E) r 0∈H;simp [push],?_⟩
    change Integrable (fun z ↦ (loss (push (e:E) r 0) z-loss e z)/(r*G)) μ
    simp [push]

end LastIterate.Normalization

