module
public import LastIterate.PopulationRisk
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The unit-Lipschitz, convex McShane--Whitney extension in the normalized
paper. It is a function of the *sample loss*, not just the population risk.
There is no assumption that a sample loss has a minimizer or a lower bound.
Compactness is only used to put the uniform topology on varying losses. -/
public section
namespace LastIterate.Panel
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] {H : Set E}

@[expose] noncomputable def extendUnit (H : Set E) (f : H → ℝ) (x : E) : ℝ :=
  ⨅ u : H, f u + dist x (u:E)

theorem extend_family_bdd {f : H → ℝ} (hf : LipschitzWith 1 f) (u : H) (x : E) :
    BddBelow (range (fun v : H ↦ f v + dist x (v:E))) := by
  refine ⟨f u - dist (u:E) x, ?_⟩
  rintro _ ⟨v,rfl⟩
  have hh : |f u - f v| ≤ dist u v := by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hf.dist_le_mul u v
  have hd : f u - f v ≤ dist (u:E) (v:E) := (le_abs_self _).trans hh
  linarith only [hd,dist_triangle (u:E) x (v:E)]

theorem extend_le_test {f : H → ℝ} (hf : LipschitzWith 1 f) (x : E) (v : H) :
    extendUnit H f x ≤ f v + dist x (v:E) := ciInf_le (extend_family_bdd hf v x) v

theorem extend_agrees {f : H → ℝ} (hf : LipschitzWith 1 f) (u : H) : extendUnit H f u = f u := by
  let _ : Nonempty H := ⟨u⟩
  refine le_antisymm (by simpa using extend_le_test hf (u:E) u) (le_ciInf ?_)
  intro v
  have hh : |f u - f v| ≤ dist u v := by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hf.dist_le_mul u v
  have hd : f u - f v ≤ dist (u:E) (v:E) := (le_abs_self _).trans hh
  linarith only [hd]

theorem extend_sub_le [Nonempty H] {f g : H → ℝ} (hf : LipschitzWith 1 f) {b : ℝ}
    (hfg : ∀ u, f u - g u ≤ b) (x y : E) : extendUnit H f x - extendUnit H g y ≤ dist x y + b := by
  have h : extendUnit H f x - (dist x y+b) ≤ extendUnit H g y := by
    apply le_ciInf
    intro v
    linarith only [extend_le_test hf x v,hfg v,dist_triangle x y (v:E)]
  linarith only [h]

theorem extend_lipschitz [Nonempty H] {f : H → ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (extendUnit H f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  have h x y := extend_sub_le hf (g := f) (b := 0) (by simp) x y
  exact ⟨by linarith only [h y x,dist_comm y x],by linarith only [h x y]⟩

/-- Convexity by partial minimization. Approximate the two infima
independently; their convex combination is a feasible test point. -/
theorem extend_convex [NormedSpace ℝ E] [Nonempty H] {F : E → ℝ} (hc : ConvexOn ℝ H F)
    (hf : LipschitzWith 1 (fun u : H ↦ F u)) :
    ConvexOn ℝ univ (extendUnit H (fun u ↦ F u)) := by
  let f : H → ℝ := fun u ↦ F u
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  change extendUnit H f (a • x+b • y) ≤ a*extendUnit H f x+b*extendUnit H f y
  by_contra! hbad
  let ε := (extendUnit H f (a • x+b • y) - (a*extendUnit H f x+b*extendUnit H f y))/2
  have he : 0 < ε := by dsimp [ε]; linarith only [hbad]
  obtain ⟨u,hu⟩ := exists_lt_of_ciInf_lt (f := fun u : H ↦ f u+dist x (u:E))
    (lt_add_of_pos_right (extendUnit H f x) he)
  obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt (f := fun v : H ↦ f v+dist y (v:E))
    (lt_add_of_pos_right (extendUnit H f y) he)
  let w : H := ⟨a • (u:E)+b • (v:E),hc.1 u.2 v.2 ha hb hab⟩
  have hw : f w ≤ a*f u + b*f v := hc.2 u.2 v.2 ha hb hab
  have hd : dist (a • x+b • y) (w:E) ≤ a*dist x (u:E)+b*dist y (v:E) := by
    simp only [dist_eq_norm,w]
    rw [show a • x+b • y-(a • (u:E)+b • (v:E))=a • (x-u)+b • (y-v) by module]
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] using
      norm_add_le (a • (x-u)) (b • (y-v))
  have hw' := extend_le_test hf (a • x+b • y) w
  change extendUnit H f (a • x+b • y) ≤ f w + dist _ _ at hw'
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hu.le ha) (mul_le_mul_of_nonneg_left hv.le hb)
  change a*(f u+dist x (u:E))+b*(f v+dist y (v:E)) ≤
    a*(extendUnit H f x+ε)+b*(extendUnit H f y+ε) at hsum
  have hε : a*ε+b*ε=ε := by rw [← add_mul,hab,one_mul]
  have hfinal : extendUnit H f (a • x+b • y) ≤ (a*extendUnit H f x+b*extendUnit H f y)+ε := by
    linarith only [hw',hw,hd,hsum,hε]
  dsimp only [ε] at hfinal
  linarith only [hbad,hfinal]

/-- Exact two-parameter stability in the ambient position and the uniform
norm on sample functions. This gives the joint continuity used in the
measurable selection argument. -/
theorem extend_joint_bound [Nonempty H] [CompactSpace H] (f g : C(H,ℝ))
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (x y : E) :
    dist (extendUnit H f x) (extendUnit H g y) ≤ dist x y + dist f g := by
  have hsub (f g : C(H,ℝ)) (hf : LipschitzWith 1 f) (x y : E) :
      extendUnit H f x - extendUnit H g y ≤ dist x y + dist f g := by
    apply extend_sub_le hf
    intro u
    have hh := ContinuousMap.dist_apply_le_dist (f := f) (g := g) u
    rw [Real.dist_eq] at hh
    exact (le_abs_self _).trans hh
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [hsub g f hg y x,dist_comm y x,dist_comm g f],hsub f g hf x y⟩

theorem extend_joint_continuous [Nonempty H] [CompactSpace H] :
    Continuous (fun q : E × {f : C(H,ℝ) // LipschitzWith 1 f} ↦ extendUnit H q.2.val q.1) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := extend_joint_bound x.2.val y.2.val x.2.2 y.2.2 x.1 y.1
  refine h.trans ?_
  rw [Prod.dist_eq]
  change dist x.1 y.1 + dist x.2 y.2 ≤ (2:ℝ)*max (dist x.1 y.1) (dist x.2 y.2)
  linarith only [le_max_left (dist x.1 y.1) (dist x.2 y.2),le_max_right (dist x.1 y.1) (dist x.2 y.2)]

variable {Z : Type*} [MeasurableSpace Z] [MeasurableSpace E] [NormedSpace ℝ E]
    {μ : MeasureTheory.Measure Z} {loss : E → Z → ℝ}

/-- Specialization to the actual random sample loss minus the fixed-anchor
loss. The integrable anchor used to define the risk need not be this point.
The three conclusions hold for *each* z; none is a population assertion. -/
theorem normalized_sample_extension (p : PopulationLossOn H μ loss 1) (ref : H) (z : Z) :
    let F := fun x ↦ loss x z - loss ref z
    let ext := extendUnit H (fun u ↦ F u)
    (∀ x ∈ H, ext x = F x) ∧ LipschitzWith 1 ext ∧ ConvexOn ℝ univ ext := by
  intro F ext
  let _ : Nonempty H := ⟨ref⟩
  have hf : LipschitzWith 1 (fun u : H ↦ F u) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, F, Real.dist_eq, sub_sub_sub_cancel_right]
    change _ ≤ 1 * dist (x:E) (y:E)
    rw [dist_eq_norm]
    exact p.sample_lipschitz x x.2 y y.2 z
  have hc : ConvexOn ℝ H F := by
    simpa only [F,sub_eq_add_neg,Pi.add_def] using (p.sample_convex z).add_const (-loss ref z)
  exact ⟨fun x hx ↦ extend_agrees hf ⟨x,hx⟩, extend_lipschitz hf, extend_convex hc hf⟩

end LastIterate.Panel
