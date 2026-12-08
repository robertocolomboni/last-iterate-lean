module
public import LastIterate.Dimension.Core
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Put the 2k core coordinates and a genuine, orthogonal delay coordinate
into the specified Euclidean ambient, ignoring all remaining coordinates. -/
public section
namespace LastIterate.Dimension
open Real Set
open scoped BigOperators InnerProductSpace
noncomputable section

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)
structure Axes (k d : ℕ) where
  embed : CoreSpace k →ₗᵢ[ℝ] Ambient d
  axis : Ambient d
  unit : ‖axis‖=1
  orth : ∀ x,⟪axis,embed x⟫_ℝ=0

set_option maxHeartbeats 300000 in
theorem exists_axes {k d : ℕ} (hd : 2*k+1≤d) : Nonempty (Axes k d) := by
  classical
  let m := Fintype.card (Option (Index k))
  have hm : m=2*k+1 := by simp [m,Index,two_mul]
  let idx : Option (Index k) ↪ Fin d := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (hm.le.trans hd))
  let C := EuclideanSpace.basisFun (Index k) ℝ
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  let v (i : Index k) := B (idx (some i))
  let T := C.toBasis.constr ℝ v
  have hT (i : Index k) : T (C i)=v i := C.toBasis.constr_basis _ _ _
  have hV : Orthonormal ℝ v := B.orthonormal.comp (fun i ↦ idx (some i)) (idx.injective.comp (Option.some_injective _))
  have htv : Orthonormal ℝ (T ∘ C.toBasis) := by
    rw [show T ∘ C.toBasis=v from funext hT]; exact hV
  let A := T.isometryOfOrthonormal (v := C.toBasis) C.orthonormal htv
  let e := B (idx none)
  refine ⟨⟨A,e,B.orthonormal.1 _,fun x ↦ ?_⟩⟩
  let F : CoreSpace k →ₗ[ℝ] ℝ := (innerSL ℝ e).toLinearMap.comp T
  have hzero : F=0 := C.toBasis.ext (fun i ↦ by
    change ⟪e,T (C i)⟫_ℝ=0
    rw [hT]
    exact B.orthonormal.2 (idx.injective.ne (by simp : (none : Option (Index k)) ≠ some i)))
  exact LinearMap.congr_fun hzero x

namespace Axes
variable {k d : ℕ} (A : Axes k d)

@[expose] def point (u : CoreSpace k) (t : ℝ) := A.embed u+t • A.axis

theorem axis_score (u : CoreSpace k) (t : ℝ) : ⟪A.axis,A.point u t⟫_ℝ=t := by
  simp [point,inner_add_right,real_inner_smul_right,A.orth,A.unit]
theorem core_score (v u : CoreSpace k) (t : ℝ) : ⟪A.embed v,A.point u t⟫_ℝ=⟪v,u⟫_ℝ := by
  simp [point,inner_add_right,real_inner_smul_right,A.embed.inner_map_map,
    real_inner_comm A.axis (A.embed v),A.orth]
theorem point_norm (u : CoreSpace k) (t : ℝ) : ‖A.point u t‖≤‖u‖+|t| := by
  exact (norm_add_le ..).trans_eq (by rw [A.embed.norm_map,norm_smul,A.unit,mul_one,Real.norm_eq_abs])
theorem point_injective {u v : CoreSpace k} {s t : ℝ} (h : A.point u s=A.point v t) : u=v ∧ s=t := by
  have ht : s=t := by rw [← A.axis_score u s,← A.axis_score v t,h]
  subst t
  exact ⟨A.embed.injective (add_right_cancel h),rfl⟩

end Axes
end
end LastIterate.Dimension
