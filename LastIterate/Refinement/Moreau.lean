module
public import LastIterate.Tracking.Displacement
/-! The Moreau envelope of the actual constrained population objective;
the old proximal point is a feasible comparator in the next envelope. -/
public section
namespace LastIterate.Refinement
open Set Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {H : Set E} {F : E → ℝ}

@[expose] noncomputable def moreau (o : ProxObjective H F) (a : ℝ) (ha : 0<a) (x : E) : ℝ :=
  F (o.prox a ha x) + (o.proxDisplacement a x)^2/(2*a)

theorem moreau_test (o : ProxObjective H F) {a : ℝ} (ha : 0<a) (x : E) {u : E} (hu : u∈H) :
    moreau o a ha x ≤ F u+‖x-u‖^2/(2*a) := by
  have h := isMinOn_iff.mp (o.prox_spec ha x).2 u hu
  rw [moreau,o.proxDisplacement_eq ha,norm_sub_rev x u,norm_sub_rev x (o.prox a ha x)]
  exact h

theorem prox_cap (o : ProxObjective H F) (hlip : ∀ x∈H,∀ y∈H,|F x-F y|≤‖x-y‖)
    {a : ℝ} (ha : 0<a) {x : E} (hx : x∈H) : o.proxDisplacement a x≤a := by
  have h := o.feasibleOrbit_step_le ha (by norm_num : (0:ℝ)≤1) (by simpa using hlip) 0 ⟨x,hx⟩
  simpa [ProxObjective.feasibleOrbit,ProxObjective.orbit_succ,o.proxDisplacement_eq ha,norm_sub_rev] using h

theorem support_gain (o : ProxObjective H F) {a : ℝ} (ha : 0<a) {x : E} (hx : x∈H) :
    (o.proxDisplacement a x)^2/a ≤ F x-F (o.prox a ha x) := by
  have hh := o.prox_support ha x x hx
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,← o.proxDisplacement_eq ha] at hh
  rw [div_eq_inv_mul]; linarith only [hh]

theorem moreau_gap (o : ProxObjective H F) (hlip : ∀ x∈H,∀ y∈H,|F x-F y|≤‖x-y‖)
    {a : ℝ} (ha : 0<a) {x : E} (hx : x∈H) :
    F x-a≤moreau o a ha x ∧ moreau o a ha x≤F x := by
  have hl := (le_abs_self _).trans (hlip _ hx _ (o.prox_spec ha x).1)
  rw [← o.proxDisplacement_eq ha] at hl
  exact ⟨by unfold moreau; linarith only [hl,prox_cap o hlip ha hx,
    div_nonneg (sq_nonneg (o.proxDisplacement a x)) (show 0≤2*a by positivity)],by simpa using moreau_test o ha x hx⟩

theorem moreau_halving (o : ProxObjective H F) {a : ℝ} (ha : 0<a) (x : E) :
    0 ≤ moreau o (a/2) (by positivity) x-moreau o a ha x ∧
    moreau o (a/2) (by positivity) x-moreau o a ha x ≤ (o.proxDisplacement a x)^2/(2*a) := by
  have h₁ := moreau_test o ha x (o.prox_spec (half_pos ha) x).1
  have h₂ := moreau_test o (half_pos ha) x (o.prox_spec ha x).1
  rw [← o.proxDisplacement_eq (half_pos ha)] at h₁
  rw [← o.proxDisplacement_eq ha] at h₂
  constructor
  · unfold moreau at *; field_simp at *; nlinarith only [h₁,sq_nonneg (o.proxDisplacement (a/2) x)]
  · unfold moreau at *; field_simp at *; nlinarith only [h₂]

theorem signed_drift_pathwise (o : ProxObjective H F) {f : E → ℝ} {x x' : E} (hx : x∈H)
    {η v : ℝ} (hη : 0<η) (hv : 1<v)
    (hstep : ∀ u∈H,2*η*(f x-f u)≤‖x-u‖^2-‖x'-u‖^2+η^2) :
    let a := η*v
    let b := η*(v-1)
    let p := o.prox a (by positivity [show 0<v by linarith]) x
    moreau o b (by positivity [show 0<v-1 by linarith]) x' ≤
      moreau o a (by positivity [show 0<v by linarith]) x+
      η*(1-(o.proxDisplacement a x)^2/(η^2*v))/(2*(v-1))+
      (F x-F p-(f x-f p))/(v-1) := by
  intro a b p
  have hv' : 0<v := by linarith
  have hv1 : 0<v-1 := by linarith
  have ha : 0<a := mul_pos hη hv'
  have hb : 0<b := mul_pos hη hv1
  have hs := hstep p (o.prox_spec ha x).1
  have hp := (div_le_iff₀ ha).mp (support_gain o ha hx)
  have ht := moreau_test o hb x' (o.prox_spec ha x).1
  rw [← o.proxDisplacement_eq ha] at hs
  refine ht.trans ?_
  rw [moreau]
  change F p+‖x'-p‖^2/(2*(η*(v-1)))≤ F p+ _ + _ + _
  dsimp only [a] at *
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hs hv'.le,hp]
end LastIterate.Refinement
