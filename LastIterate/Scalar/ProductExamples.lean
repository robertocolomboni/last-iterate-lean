module

public import LastIterate.Scalar.ProductRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact proximal and projected subgradient updates on genuine product sets -/
public section
namespace LastIterate.Scalar.Product
open Set Finset
open scoped BigOperators
variable {d : ℕ} {I : Fin d → Set ℝ}

/-- Vary one coordinate to recover its minimizer; conversely add the
component optimality inequalities. No Cartesian independence of observations. -/
theorem separable_min (F : Fin d → ℝ → ℝ) (x : Box I) :
    IsMinOn (fun v ↦ ∑ j,F j (v j)) (domain I) (ambient x) ↔ ∀ j,IsMinOn (F j) (I j) (x j) := by
  classical
  constructor
  · intro h j
    apply isMinOn_iff.mpr
    intro y hy
    let t : Box I := Function.update x j ⟨y,hy⟩
    have hh := isMinOn_iff.mp h (ambient t) (show ambient t∈domain I from fun k ↦ (t k).2)
    change ∑ k,F k (x k)≤∑ k,F k (t k) at hh
    have he : (∑ k,F k (t k))-(∑ k,F k (x k)) = F j y-F j (x j) := by
      rw [← sum_sub_distrib]
      refine (sum_eq_single j ?_ (by simp)).trans ?_
      · intro k _ hkj; simp [t,Function.update_of_ne hkj]
      · simp [t]
    linarith
  · intro h
    exact isMinOn_iff.mpr (fun v hv ↦ sum_le_sum (fun j _ ↦ isMinOn_iff.mp (h j) _ (hv j)))

/-- The quadratic is the squared Euclidean norm (the sum of coordinate
squares), not the sup norm on the bare Pi type used for storing vectors. -/
theorem exact_min_separates {η : ℝ} (f : Fin d → ℝ → ℝ) (w x : Box I) :
    IsMinOn (fun v ↦ (∑ j,f j (v j))+(∑ j,(v j-(w j:ℝ))^2)/(2*η)) (domain I) (ambient x) ↔
      ∀ j,IsExactProx (I j) (f j) η (w j) (x j) := by
  have he : (fun v : Fin d → ℝ ↦ (∑ j,f j (v j))+(∑ j,(v j-(w j:ℝ))^2)/(2*η))=
      (fun v ↦ ∑ j,(f j (v j)+‖v j-(w j:ℝ)‖^2/(2*η))) := by
    funext v; simp [sum_add_distrib,sum_div,Real.norm_eq_abs]
  rw [he,separable_min (fun j v ↦ f j v+‖v-(w j:ℝ)‖^2/(2*η)) x]
  exact ⟨fun h j ↦ ⟨(x j).2,h j⟩,fun h j ↦ (h j).2⟩

/-- A product proximal update for the given realized sample satisfies
the component one-step premise, with the actual sample-specific slope bound. -/
theorem exact_component_steps {η : ℝ} (hη : 0<η) (f : Fin d → ℝ → ℝ) (L : Fin d → ℝ)
    (hc : ∀ j,ConvexOn ℝ (I j) (f j)) (hl : ∀ j,LipschitzOnWith (L j).toNNReal (f j) (I j))
    (hL : ∀ j,0≤L j) (w x : Box I) (hp :
      IsMinOn (fun v ↦ (∑ j,f j (v j))+(∑ j,(v j-(w j:ℝ))^2)/(2*η)) (domain I) (ambient x)) :
    ∀ j (u : I j),2*η*(f j (w j)-f j u) ≤ ((w j:ℝ)-u)^2-((x j:ℝ)-u)^2+η^2*(L j)^2 := by
  intro j u
  have hx := (exact_min_separates f w x).mp hp j
  have hstep : ProximalModelStep (I j) η (L j) (w j) (x j) (f j) (f j) := by
    refine ⟨(w j).2,(x j).2,hc j,hx.2,?_⟩
    intro y hy
    refine ⟨?_,le_rfl⟩
    have h := (le_abs_self _).trans ((hl j).norm_sub_le (w j).2 hy)
    rw [Real.coe_toNNReal _ (hL j),norm_sub_rev] at h
    linarith
  simpa only [Real.norm_eq_abs,sq_abs] using one_step hη hstep u.2

/-- Euclidean projection of a full product vector separates, even for
unbounded factors. -/
theorem projection_separates (v : Fin d → ℝ) (x : Box I) :
    IsMinOn (fun y ↦ ∑ j,(y j-v j)^2) (domain I) (ambient x) ↔
      ∀ j,IsMinOn (fun y ↦ (y-v j)^2) (I j) (x j) := separable_min (fun j y ↦ (y-v j)^2) x

/-- Completing the square identifies the projected supporting-slope
step with the true proximal minimizer of its affine lower model. -/
theorem projected_scalar_step {H : Set ℝ} (hH : Convex ℝ H) {f : ℝ → ℝ} {L g η : ℝ}
    (hη : 0<η) (w x : H) (hg : |g|≤L) (hs : ∀ u∈H,f w + g*(u-(w:ℝ)) ≤ f u)
    (hp : IsMinOn (fun u ↦ (u-((w:ℝ)-η*g))^2) H x) (u : H) :
    2*η*(f w-f u) ≤ (w.val-u.val)^2-(x.val-u.val)^2+η^2*L^2 := by
  let M (v : ℝ) := f w+g*(v-(w:ℝ))
  have hc : ConvexOn ℝ H M := by
    refine ⟨hH,?_⟩
    intro v _ t _ a b _ _ h
    simp only [M,smul_eq_mul]
    nlinarith only [congrArg (fun s : ℝ ↦ s*(f w-g*(w:ℝ))) h]
  have hstep : ProximalModelStep H η L w x M f := by
    refine ⟨w.2,x.2,hc,isMinOn_iff.mpr (fun t ht ↦ ?_),?_⟩
    · have h := isMinOn_iff.mp hp t ht
      simp only [M,Real.norm_eq_abs,sq_abs]
      field_simp
      nlinarith only [h]
    · intro t ht
      refine ⟨?_,hs t ht⟩
      have h := neg_abs_le (g*(t-(w:ℝ)))
      rw [abs_mul] at h
      simp only [M,Real.norm_eq_abs]
      linarith only [h,mul_le_mul_of_nonneg_right hg (abs_nonneg (t-(w:ℝ)))]
  simpa only [Real.norm_eq_abs,sq_abs] using one_step hη hstep u.2

theorem projected_component_steps (hI : ∀ j,Convex ℝ (I j)) {η : ℝ} (hη : 0<η)
    (f : Fin d → ℝ → ℝ) (L g : Fin d → ℝ) (w x : Box I) (hg : ∀ j,|g j|≤L j)
    (hs : ∀ j u,u∈I j → f j (w j)+g j*(u-(w j:ℝ))≤f j u)
    (hp : IsMinOn (fun y ↦ ∑ j,(y j-((w j:ℝ)-η*g j))^2) (domain I) (ambient x)) :
    ∀ j (u : I j),2*η*(f j (w j)-f j u) ≤ ((w j:ℝ)-u)^2-((x j:ℝ)-u)^2+η^2*(L j)^2 :=
  fun j ↦ projected_scalar_step (hI j) hη (w j) (x j) (hg j) (hs j)
    ((projection_separates _ x).mp hp j)

end LastIterate.Scalar.Product
