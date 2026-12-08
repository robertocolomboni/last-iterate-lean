module
public import LastIterate.Dimension.Gram
public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Realize the explicit Gram data in 2k Euclidean coordinates and form
the actual slopes a_i=v_i, b_i=sqrt(eps_i)v_(k+i)-v_i. -/
public section
namespace LastIterate.Dimension
open Matrix Real
open scoped BigOperators InnerProductSpace MatrixOrder Matrix.Norms.L2Operator
noncomputable section

abbrev CoreSpace (k : ℕ) := EuclideanSpace ℝ (Index k)

theorem exists_gram_family (k : ℕ) : ∃ V : Index k → CoreSpace k,
    LinearIndependent ℝ V ∧ ∀ i j, ⟪V i,V j⟫_ℝ=gram k i j := by
  obtain ⟨B,hB⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := gram k)).mp (gram_posDef k).posSemidef.nonneg
  have hd := (gram_posDef k).isUnit
  rw [hB,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,IsUnit.mul_iff] at hd
  have hli := (Matrix.linearIndependent_col_iff_isUnit (A := B)).mpr
    ((Matrix.isUnit_iff_isUnit_det B).mpr hd.2)
  let T := (WithLp.linearEquiv 2 ℝ (Index k → ℝ)).symm
  refine ⟨fun i ↦ WithLp.toLp 2 (B.col i),hli.map' T.toLinearMap (LinearMap.ker_eq_bot.mpr T.injective),?_⟩
  intro i j
  rw [EuclideanSpace.inner_toLp_toLp,hB,Matrix.star_eq_conjTranspose,Matrix.mul_apply]
  simp [dotProduct,Matrix.col,Matrix.conjTranspose_apply,mul_comm]

@[expose] def basisVectors (k : ℕ) := (exists_gram_family k).choose
theorem vectors_indep (k : ℕ) : LinearIndependent ℝ (basisVectors k) :=
  (exists_gram_family k).choose_spec.1
theorem vectors_inner {k : ℕ} (i j : Index k) : ⟪basisVectors k i,basisVectors k j⟫_ℝ=gram k i j :=
  (exists_gram_family k).choose_spec.2 i j

@[expose] def a {k : ℕ} (i : Fin k) := basisVectors k (.inl i)
@[expose] def w {k : ℕ} (i : Fin k) := rootEps i • basisVectors k (.inr i)
@[expose] def b {k : ℕ} (i : Fin k) := w i-a i
@[expose] def direction {k : ℕ} : Index k → CoreSpace k := Sum.elim a b

theorem root_ratio {k : ℕ} {i j : Fin k} (hij : i≤j) :
    rootEps j*decay (j.val-i.val)=rootEps i := by
  unfold rootEps decay
  rw [div_mul_eq_mul_div,← pow_add,show j.rev.val+(j.val-i.val)=i.rev.val by simp only [Fin.val_rev]; omega]

theorem aa {k : ℕ} (i j : Fin k) : ⟪a i,a j⟫_ℝ=if i=j then 1-3*eps i else 0 := vectors_inner _ _
theorem aw {k : ℕ} (i j : Fin k) : ⟪a i,w j⟫_ℝ=if j ≤ i then -eps j else 0 := by
  simp only [a,w,real_inner_smul_right,vectors_inner,gram,cross]
  split <;> simp [eps,pow_two]

theorem ww {k : ℕ} (i j : Fin k) : ⟪w i,w j⟫_ℝ=if i=j then eps i else -2*eps (min i j) := by
  simp only [w,real_inner_smul_left,real_inner_smul_right,vectors_inner,gram,block]
  rcases lt_trichotomy i j with h|rfl|h
  · simp only [ite_eq_left h,ite_eq_right h.ne,min_eq_left h.le]
    have ht := root_ratio h.le
    rw [eps]
    nlinarith only [congrArg (fun y : ℝ ↦ rootEps i*y) ht]
  · simp [eps,pow_two]
  · simp only [ite_eq_left h,ite_eq_right h.ne',ite_eq_right (not_lt.mpr h.le),min_eq_right h.le]
    have ht := root_ratio h.le
    rw [eps]
    nlinarith only [congrArg (fun y : ℝ ↦ rootEps j*y) ht]

theorem ab {k : ℕ} (i j : Fin k) : ⟪a i,b j⟫_ℝ=
    if i<j then 0 else if i=j then -(1-2*eps i) else -eps j := by
  rw [b,inner_sub_right,aw,aa]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.ne,not_le.mpr h]
  · simp; ring
  · simp [h.ne',h.le,not_lt.mpr h.le]

theorem bw {k : ℕ} (i j : Fin k) : ⟪b i,w j⟫_ℝ=
    if i<j then -2*eps i else if i=j then 2*eps i else -eps j := by
  rw [b,inner_sub_left,ww,aw]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.ne,not_le.mpr h,min_eq_left h.le]
  · simp; ring
  · simp [h.ne',not_lt.mpr h.le,h.le]; ring

theorem bb {k : ℕ} (i j : Fin k) : ⟪b i,b j⟫_ℝ=
    if i=j then 1 else -eps (min i j) := by
  change ⟪b i,w j-a j⟫_ℝ=_
  rw [inner_sub_right,bw,real_inner_comm (a j) (b i),ab]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.ne,h.ne',not_lt.mpr h.le,min_eq_left h.le]; ring
  · simp
  · simp [h,h.ne',not_lt.mpr h.le,min_eq_right h.le]

theorem directions_unit {k : ℕ} (v : Index k) : ‖direction v‖≤1 := by
  cases v with
  | inl i =>
    change ‖a i‖≤1
    have h := aa i i
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq] at h
    nlinarith only [h,sq_nonneg (rootEps i),show eps i=(rootEps i)^2 from rfl]
  | inr i =>
    change ‖b i‖≤1
    have h := bb i i
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq] at h
    nlinarith

end
end LastIterate.Dimension
