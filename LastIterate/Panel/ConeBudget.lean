module
public import LastIterate.Panel.ConePotential

/-! Lemma panel:budget. The scoring potential sums over both signed
coordinate vectors. It is not a packing bound exponential in dimension. -/
public section
namespace LastIterate.Panel
open Set Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {d : ℕ}

@[expose] noncomputable def conePotential (B : OrthonormalBasis (Fin d) ℝ E) (C : PointedCone ℝ E) : ℝ :=
  ∑ j, pairDistance (B j) C

theorem cone_potential_drop (B : OrthonormalBasis (Fin d) ℝ E) {C D : PointedCone ℝ E}
    (hc : IsClosed (C:Set E)) (hCD : C ≤ D) {u : E} (hu : u ∈ D) (hun : ‖u‖ = 1)
    (hp : ‖coneProjection C hc u‖ ≤ 1/(4*Real.sqrt d)) :
    1/2 ≤ conePotential B C - conePotential B D := by
  let b : ℝ := 1/(4*Real.sqrt d)
  let a (j : Fin d) := |⟪B j,u⟫|
  have hs : ∑ j, a j^2 = 1 := by simpa [a,sq_abs,hun] using B.sum_sq_inner_right u
  have hsum : ∑ j, a j ≤ Real.sqrt d := by
    simpa only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      hs,Real.sqrt_one,one_mul] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a (fun _ ↦ 1)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hcancel : 2*b*Real.sqrt d ≤ 1/2 := by
    by_cases hd : d=0
    · simp [hd]
    · have hpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
      dsimp only [b]
      field_simp
      linarith
  have hj := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin d) _ ↦
    pairDistance_gain hc hCD hu hun (B.orthonormal.norm_eq_one i).le hp)
  change ∑ i, (a i^2-2*b*a i) ≤ ∑ i, (pairDistance (B i) C-pairDistance (B i) D) at hj
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs,Finset.sum_sub_distrib] at hj
  dsimp only [conePotential]
  linarith only [hj,(mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0:ℝ)≤2) hb)).trans hcancel]

@[expose] noncomputable def prefixChords (u : ℕ → E) (i : ℕ) : Finset E := by
  classical
  exact (Finset.range i).image u

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem prefixChords_step (u : ℕ → E) (i : ℕ) : (prefixChords u (i+1):Set E) =
    insert (u i) (prefixChords u i:Set E) := by
  classical
  simp [prefixChords,Finset.range_add_one]

omit [CompleteSpace E] in
theorem cone_potential_nonneg (B : OrthonormalBasis (Fin d) ℝ E) (C : PointedCone ℝ E) :
    0 ≤ conePotential B C := Finset.sum_nonneg (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- A finite list is encoded by its first m entries; no hypotheses on, or
use of, the other entries. The supplied basis identifies d with the exact
ambient dimension. -/
theorem panel_budget [FiniteDimensional ℝ E] (B : OrthonormalBasis (Fin d) ℝ E)
    (u : ℕ → E) (m : ℕ) (hunit : ∀ i<m, ‖u i‖ = 1)
    (hp : ∀ i<m, ‖coneProjection (PointedCone.hull ℝ (prefixChords u i:Set E))
      (positive_hull_closed _) (u i)‖ ≤ 1/(4*Real.sqrt d)) : m ≤ 4*d := by
  let C i := PointedCone.hull ℝ (prefixChords u i:Set E)
  have h0 : C 0 = ⊥ := by simp [C,prefixChords,PointedCone.hull]
  have init : conePotential B (C 0) = 2*(d:ℝ) := by
    rw [h0]
    simp [conePotential,pairDistance,Submodule.bot_coe,infDist_singleton,B.orthonormal.norm_eq_one]
    ring
  have hh (i : ℕ) (hi : i≤m) : (i:ℝ)/2 + conePotential B (C i) ≤ 2*d := by
    induction i with
    | zero => simp [init]
    | succ i ih =>
      have hl : C i ≤ C (i+1) := by
        apply Submodule.span_mono
        rw [prefixChords_step]
        exact subset_insert _ _
      have hm : u i ∈ C (i+1) := PointedCone.subset_hull (by
        rw [prefixChords_step]; exact mem_insert _ _)
      have hdrop := cone_potential_drop B (positive_hull_closed _) hl hm (hunit i hi) (hp i hi)
      push_cast
      linarith only [hdrop,ih (Nat.le_of_lt hi)]
  have hfinal : (m:ℝ) ≤ 4*(d:ℝ) := by linarith only [hh m le_rfl, cone_potential_nonneg B (C m)]
  exact_mod_cast hfinal

@[expose] noncomputable def earlierChords {m : ℕ} {V : Type*} (u : Fin m → V) (i : Fin m) : Finset V := by
  classical
  exact (Finset.univ.filter (fun j ↦ j < i)).image u

/-- Source interface without an auxiliary choice of basis or extension
of the input list. The cone at i uses exactly entries strictly before i. -/
theorem panel_budget_finite {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (hunit : ∀ i, ‖u i‖ = 1)
    (hp : ∀ i, ‖coneProjection (PointedCone.hull ℝ (earlierChords u i : Set _))
      (positive_hull_closed _) (u i)‖ ≤ 1/(4*Real.sqrt d)) : m ≤ 4*d := by
  classical
  let v (k : ℕ) := if h : k < m then u ⟨k,h⟩ else 0
  apply panel_budget (EuclideanSpace.basisFun (Fin d) ℝ) v m (fun i hi ↦ by simpa [v,hi] using hunit ⟨i,hi⟩)
  intro i hi
  let k : Fin m := ⟨i,hi⟩
  have he : prefixChords v i = earlierChords u k := by
    ext x
    simp only [prefixChords,earlierChords,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,hj.trans hi⟩,hj,by simp [v,hj.trans hi]⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j.val,hj,by simp [v,j.isLt]⟩
  simpa only [he, v, dite_eq_left hi, k] using hp k

end LastIterate.Panel
