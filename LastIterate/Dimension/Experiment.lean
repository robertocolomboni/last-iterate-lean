module
public import LastIterate.Dimension.Axes
import Mathlib.Analysis.Convex.MetricSpace

/-! Actual deterministic projected-subgradient experiments and the
manuscript's initial-center unit-ball worst excess. -/
public section
namespace LastIterate.Dimension
open Set Metric Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

structure Example (d n : ℕ) (D G η : ℝ) (H : Set (Ambient d)) where
  f : Ambient d → ℝ
  convex : ConvexOn ℝ H f
  lip : LipschitzOnWith G.toNNReal f H
  g : Ambient d → Ambient d
  measurable : Measurable g
  unit : ∀ x∈H, ‖g x‖≤G
  supports : ∀ x∈H, ∀ y∈H,f x+⟪g x,y-x⟫_ℝ≤f y
  minpoint : Ambient d
  min_mem : minpoint∈H
  min_dist : ‖minpoint‖≤D
  minimizes : IsMinOn f H minpoint
  W : ℕ → Ambient d
  init : W 0=0
  feasible : ∀ t≤n,W t∈H
  updates : ∀ i : Fin n, IsMinOn (fun y ↦ dist y (W i.val-η • g (W i.val))) H (W (i.val+1))

@[expose] def Example.gap {d n : ℕ} {D G η : ℝ} {H : Set (Ambient d)} (X : Example d n D G η H) :=
  X.f (X.W n)-X.f X.minpoint
abbrev ballDomain (d : ℕ) := Metric.closedBall (0 : Ambient d) 1
@[expose] def unitWorst (d n : ℕ) (η : ℝ) :=
  sSup (Set.range (Example.gap (d := d) (n := n) (D := 1) (G := 1) (η := η) (H := ballDomain d)))
theorem unitWorst_upper_set (d n : ℕ) (η : ℝ) : BddAbove (Set.range (Example.gap (d := d)
    (n := n) (D := 1) (G := 1) (η := η) (H := ballDomain d))) := by
  refine ⟨2,?_⟩
  rintro _ ⟨X,rfl⟩
  have h := X.lip.dist_le_mul _ (X.feasible n le_rfl) _ X.min_mem
  simp only [Real.toNNReal_one,NNReal.coe_one,one_mul,Real.dist_eq] at h
  have h₁ := (mem_closedBall.mp (X.feasible n le_rfl))
  have h₂ := (mem_closedBall.mp X.min_mem)
  change X.f (X.W n)-X.f X.minpoint≤2
  rw [dist_comm X.minpoint 0] at h₂
  exact (le_abs_self _).trans (h.trans ((dist_triangle (X.W n) 0 X.minpoint).trans
    (show dist (X.W n) 0+dist 0 X.minpoint≤2 by linarith)))
theorem Example.le_unitWorst {d n : ℕ} {η : ℝ} (X : Example d n 1 1 η (ballDomain d)) : X.gap≤unitWorst d n η :=
  le_csSup (unitWorst_upper_set ..) ⟨X,rfl⟩

theorem proj_if_feasible {E : Type*} [PseudoMetricSpace E] {H : Set E} (y : E) :
    IsMinOn (fun x ↦ dist x y) H y :=
  isMinOn_iff.mpr fun x _ ↦ by rw [dist_self]; exact dist_nonneg

end
end LastIterate.Dimension
