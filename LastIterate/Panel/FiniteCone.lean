module
public import LastIterate.Panel.ConeGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A finitely generated positive hull is closed.  Eliminating the
coefficient of one newly inserted ray leaves finitely many homogeneous
half-space constraints. This proves the compactness premise used by Sion. -/
public section
namespace LastIterate.Panel
open Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cone_insert_mem (U : Set E) (u x : E) :
    x ∈ PointedCone.hull ℝ (insert u U) ↔ ∃ t : ℝ, 0 ≤ t ∧ x-t • u ∈ PointedCone.hull ℝ U := by
  rw [PointedCone.hull,Submodule.span_insert,Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,z,hz,h⟩
    obtain ⟨t,ht,rfl⟩ := PointedCone.mem_hull_singleton.mp hy
    exact ⟨t,ht,by simpa only [← h,add_sub_cancel_left] using hz⟩
  · rintro ⟨t,ht,hx⟩
    exact ⟨t • u,PointedCone.mem_hull_singleton.mpr ⟨t,ht,rfl⟩,x-t • u,hx,by abel⟩

private theorem feasible_ray {ι : Type*} (J : Set ι) (hf : J.Finite) (a b : ι → ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ ∀ j ∈ J, t*b j ≤ a j) ↔
      (∀ j ∈ J, 0 ≤ b j → 0 ≤ a j) ∧
      (∀ i ∈ J, ∀ j ∈ J, b i < 0 → 0 < b j → a i/b i ≤ a j/b j) := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨fun j hj hb ↦ (mul_nonneg ht hb).trans (h j hj),fun i hi j hj hn hp ↦
      ((div_le_iff_of_neg hn).mpr (h i hi)).trans ((le_div_iff₀ hp).mpr (h j hj))⟩
  · rintro ⟨hn,hp⟩
    let I := {i ∈ J | b i < 0}
    let S := insert (0:ℝ) ((fun i ↦ a i/b i) '' I)
    have hfin : S.Finite := ((hf.subset (fun _ h ↦ (show _ ∧ _ from h).1)).image _).insert _
    have h0 : (0:ℝ) ∈ S := mem_insert _ _
    refine ⟨sSup S,le_csSup hfin.bddAbove h0,fun j hj ↦ ?_⟩
    rcases lt_trichotomy (b j) 0 with hb|hb|hb
    · apply (div_le_iff_of_neg hb).mp
      exact le_csSup hfin.bddAbove (mem_insert_of_mem _ ⟨j,⟨hj,hb⟩,rfl⟩)
    · simpa only [hb,mul_zero] using hn j hj hb.ge
    · apply (le_div_iff₀ hb).mp
      apply csSup_le ⟨_,h0⟩
      rintro _ (rfl|⟨i,⟨hi,hi'⟩,rfl⟩)
      · exact div_nonneg (hn j hj hb.le) hb.le
      · exact hp i hi j hj hi' hb

/-- Finite list of closed linear inequalities for the actual positive
hull, not its topological closure or its bipolar. -/
theorem positive_hull_halfspaces [FiniteDimensional ℝ E] (U : Finset E) :
    ∃ J : Set (E →L[ℝ] ℝ), J.Finite ∧
      ∀ x, x ∈ PointedCone.hull ℝ (U : Set E) ↔ ∀ l ∈ J, 0 ≤ (l:E → ℝ) x := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    let B := stdOrthonormalBasis ℝ E
    let l (i : Fin (Module.finrank ℝ E)) := innerSL ℝ (B i)
    refine ⟨range l ∪ range (fun i ↦ -l i),(finite_range l).union (finite_range _),fun x ↦ ?_⟩
    simp only [Finset.coe_empty, PointedCone.hull, Submodule.span_empty,Submodule.mem_bot]
    constructor
    · rintro rfl f _; simp
    · intro h
      have eq (i) : ⟪B i,x⟫ = 0 := by
        have h₁ := h _ (Or.inl (mem_range_self i))
        have h₂ := h _ (Or.inr (mem_range_self i))
        change 0 ≤ ⟪B i,x⟫ at h₁
        change 0 ≤ -⟪B i,x⟫ at h₂
        linarith
      rw [← B.sum_repr' x]
      simp only [eq,zero_smul,Finset.sum_const_zero]
  | @insert u U _ ih =>
    obtain ⟨J,hJ,h⟩ := ih
    let D := {l ∈ J | 0 ≤ l u}
    let N := {l ∈ J | l u < 0}
    let P := {l ∈ J | 0 < l u}
    let f (q : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) := (q.2 u)⁻¹ • q.2 - (q.1 u)⁻¹ • q.1
    have hn : N.Finite := hJ.subset (fun _ h ↦ h.1)
    have hp : P.Finite := hJ.subset (fun _ h ↦ h.1)
    refine ⟨D ∪ f '' (N ×ˢ P),(hJ.subset (fun _ (h : _ ∈ D) ↦ h.1)).union ((hn.prod hp).image f),fun x ↦ ?_⟩
    rw [Finset.coe_insert,cone_insert_mem]
    simp_rw [h, map_sub,map_smul,smul_eq_mul, sub_nonneg]
    rw [feasible_ray J hJ (fun l ↦ l x) (fun l ↦ l u)]
    have he (i j : E →L[ℝ] ℝ) : 0 ≤ f (i,j) x ↔ i x/i u ≤ j x/j u := by
      change 0 ≤ (j u)⁻¹*j x-(i u)⁻¹*i x ↔ _
      rw [sub_nonneg,div_eq_inv_mul,div_eq_inv_mul]
    constructor
    · rintro ⟨h₁,h₂⟩ l (hl|⟨⟨i,j⟩,⟨hi,hj⟩,rfl⟩)
      · exact h₁ l hl.1 hl.2
      · exact (he i j).mpr (h₂ i hi.1 j hj.1 hi.2 hj.2)
    · intro hall
      exact ⟨fun l hl hl' ↦ hall l (Or.inl ⟨hl,hl'⟩),fun i hi j hj hi' hj' ↦
        (he i j).mp (hall _ (Or.inr ⟨(i,j),⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩,rfl⟩))⟩

theorem positive_hull_closed [FiniteDimensional ℝ E] (U : Finset E) :
    IsClosed (PointedCone.hull ℝ (U : Set E) : Set E) := by
  obtain ⟨J,_,h⟩ := positive_hull_halfspaces U
  rw [show (PointedCone.hull ℝ (U : Set E) : Set E) = ⋂ l : J, {x | 0 ≤ l.val x} by
    ext x; simp only [mem_iInter,Subtype.forall]; exact h x]
  exact isClosed_iInter fun l ↦ isClosed_le continuous_const l.val.continuous

end LastIterate.Panel
