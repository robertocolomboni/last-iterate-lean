module
public import LastIterate.Dimension.Experiment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Transfer scalar witnesses to the *whole* d-dimensional unit ball,
or the full Euclidean space, by one coordinate. Only the path is a line:
the metric projection is compared with every feasible ambient point. -/
public section
namespace LastIterate.Dimension
open Set Real Metric MeasureTheory
open scoped InnerProductSpace
noncomputable section

structure ScalarRecord (S : Set ℝ) (n : ℕ) (η : ℝ) where
  f : ℝ → ℝ
  convex : ConvexOn ℝ univ f
  lip : LipschitzWith 1 f
  g : ℝ → ℝ
  measurable : Measurable g
  unit : ∀ x,|g x|≤1
  supports : ∀ x y,f x+g x*(y-x)≤f y
  u : ℝ
  feasible_u : u∈S
  radius : |u|≤1
  minimizes : IsMinOn f S u
  w : ℕ → ℝ
  init : w 0=0
  feasible : ∀ t≤n,w t∈S
  projects : ∀ i : Fin n, IsMinOn (fun v ↦ dist v (w i.val-η*g (w i.val))) S (w (i.val+1))

variable {d n : ℕ} {η : ℝ} {S : Set ℝ} {H : Set (Ambient d)}
@[expose] def coord (e x : Ambient d) := ⟪e,x⟫_ℝ
theorem coord_line {e : Ambient d} (he : ‖e‖=1) (t : ℝ) : coord e (t • e)=t := by
  simp [coord,real_inner_smul_right,he]
theorem coord_lip {e : Ambient d} (he : ‖e‖=1) : LipschitzWith 1 (coord e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [coord,← inner_sub_right,dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul,he] using
    abs_real_inner_le_norm e (x-y)
theorem unit_axis {d : ℕ} (hd : 0<d) : ∃ e : Ambient d,‖e‖=1 :=
  ⟨(EuclideanSpace.basisFun (Fin d) ℝ) ⟨0,hd⟩,(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _⟩

theorem lift_record (X : ScalarRecord S n η) (hH : Convex ℝ H) {e : Ambient d} (he : ‖e‖=1)
    (hcoord : ∀ x∈H,coord e x∈S) (hline : ∀ r∈S,r • e∈H) :
    ∃ Y : Example d n 1 1 η H, Y.gap=X.f (X.w n)-X.f X.u := by
  let Y : Example d n 1 1 η H := {
    f := fun x ↦ X.f (coord e x)
    convex := ⟨hH,fun x _ y _ a b ha hb hab ↦ by
      simpa only [coord,inner_add_right,real_inner_smul_right,smul_eq_mul] using
        X.convex.2 (Set.mem_univ (coord e x)) (Set.mem_univ (coord e y)) ha hb hab⟩
    lip := by
      rw [Real.toNNReal_one]
      change LipschitzOnWith 1 (X.f ∘ coord e) H
      simpa only [one_mul] using (X.lip.comp (coord_lip he)).lipschitzOnWith (s := H)
    g := fun x ↦ X.g (coord e x) • e
    measurable := (X.measurable.comp (coord_lip he).continuous.measurable).smul_const e
    unit := fun x _ ↦ by simpa only [norm_smul,he,mul_one,Real.norm_eq_abs] using X.unit (coord e x)
    supports := fun x _ y _ ↦ by
      simpa only [coord,real_inner_smul_left,inner_sub_right,mul_sub] using X.supports (coord e x) (coord e y)
    minpoint := X.u • e
    min_mem := hline _ X.feasible_u
    min_dist := by simpa only [norm_smul,Real.norm_eq_abs,he,mul_one] using X.radius
    minimizes := isMinOn_iff.mpr fun x hx ↦ by rw [coord_line he]; exact isMinOn_iff.mp X.minimizes _ (hcoord x hx)
    W := fun t ↦ X.w t • e
    init := by rw [X.init,zero_smul]
    feasible := fun t ht ↦ hline _ (X.feasible t ht)
    updates := fun i ↦ by
      apply isMinOn_iff.mpr
      intro y hy
      rw [coord_line he,smul_smul,← sub_smul]
      let q := X.w i.val-η*X.g (X.w i.val)
      have hl : dist (X.w (i.val+1) • e) (q • e)=dist (X.w (i.val+1)) q := by
        rw [dist_eq_norm,← sub_smul,norm_smul,he,mul_one,Real.dist_eq,Real.norm_eq_abs]
      rw [hl]
      have h := (coord_lip he).dist_le_mul y (q • e)
      simp only [coord_line he,NNReal.coe_one,one_mul] at h
      exact (isMinOn_iff.mp (X.projects i) (coord e y) (hcoord y hy)).trans h }
  exact ⟨Y,by change X.f (coord e (X.w n • e))-X.f (coord e (X.u • e))=_; rw [coord_line he,coord_line he]⟩

theorem lift_ball (hd : 0<d) (X : ScalarRecord (Icc (-1) 1) n η) :
    X.f (X.w n)-X.f X.u≤unitWorst d n η := by
  obtain ⟨e,he⟩ := unit_axis hd
  obtain ⟨Y,hY⟩ := lift_record X (convex_closedBall (0 : Ambient d) 1) he (fun x hx ↦ by
    have hb := abs_real_inner_le_norm e x
    simp only [he,one_mul] at hb
    exact abs_le.mp (hb.trans (by simpa using hx : ‖x‖≤1))) (fun r hr ↦ by
    simpa [Metric.mem_closedBall,norm_smul,he] using abs_le.mpr hr)
  exact hY.symm.le.trans Y.le_unitWorst

theorem lift_univ (hd : 0<d) (X : ScalarRecord univ n η) :
    ∃ Y : Example d n 1 1 η univ, Y.gap=X.f (X.w n)-X.f X.u := by
  obtain ⟨e,he⟩ := unit_axis hd
  exact lift_record X convex_univ he (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)

end
end LastIterate.Dimension
