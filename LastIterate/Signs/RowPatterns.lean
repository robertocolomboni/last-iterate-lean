module

public import LastIterate.Signs.RowReferences
public import LastIterate.Signs.Arrangements

/-! # The 4Mm hyperplanes in the paired augmented-row tests -/
public section
namespace LastIterate.Signs

open Module MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

abbrev RowVector (q : ℕ) := EuclideanSpace ℝ (Fin q)
abbrev AugmentedRow (q M : ℕ) := RowVector q × (Fin M → RowVector q)

variable {q M m : ℕ} [NeZero M]

/-- The manuscript's augmented comparison. -/
@[expose] noncomputable def rowPasses (θ : ℝ) (y : AugmentedRow q M) (v : RowVector q) : Prop :=
  θ * referenceMax (fun x ↦ ⟪v,x⟫) y.2 ≤ ⟪v,y.1⟫

theorem measurableSet_rowPasses (θ : ℝ) (v : RowVector q) :
    MeasurableSet {y : AugmentedRow q M | rowPasses θ y v} := by
  apply measurableSet_le
  · exact measurable_const.mul ((measurable_referenceMax (innerSL ℝ v).continuous.measurable).comp measurable_snd)
  · exact (innerSL ℝ v).continuous.measurable.comp measurable_fst

/-- Both signs of every reference score are tested against the primary row
score; this includes equalities exactly. -/
theorem rowPasses_iff_forms {θ : ℝ} (hθ : 0 ≤ θ) (y : AugmentedRow q M) (v : RowVector q) :
    rowPasses θ y v ↔ ∀ j, 0 ≤ ⟪v,y.1⟫ - θ*⟪v,y.2 j⟫ ∧
      0 ≤ ⟪v,y.1⟫ + θ*⟪v,y.2 j⟫ := by
  constructor
  · intro h j
    have hm := (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ |⟪v,y.2 j⟫|) (Finset.mem_univ j)) hθ).trans h
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self ⟪v,y.2 j⟫) hθ
    have h2 := mul_le_mul_of_nonneg_left (neg_le_abs ⟪v,y.2 j⟫) hθ
    constructor <;> linarith
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |⟪v,y.2 j⟫|)
    change θ * Finset.univ.sup' Finset.univ_nonempty _ ≤ _
    rw [hj]
    rcases le_total 0 ⟪v,y.2 j⟫ with hj | hj
    · rw [abs_of_nonneg hj]
      linarith only [(h j).1]
    · rw [abs_of_nonpos hj, mul_neg]
      linarith only [(h j).2]

theorem isClosed_rowPasses {θ : ℝ} (hθ : 0 ≤ θ) (y : AugmentedRow q M) :
    IsClosed {v : RowVector q | rowPasses θ y v} := by
  simp_rw [rowPasses_iff_forms hθ, Set.ofPred_forall, Set.ofPred_and]
  apply isClosed_iInter
  intro j
  exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop))

private lemma nonneg_iff_ternarySign_ne_zero (a : ℝ) : 0 ≤ a ↔ ternarySign a ≠ 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [ternarySign, ha, not_le_of_gt ha]
  · simp [ternarySign]
  · simp [ternarySign, not_lt_of_gt ha, ne_of_gt ha, le_of_lt ha]

/-- Joint Boolean pass patterns in two arbitrary deterministic arrays of m
augmented rows. A single v is used in every row and both arrays. -/
@[expose] noncomputable def pairedPassPatterns (θ : ℝ) (y : Bool × Fin m → AugmentedRow q M) :
    Finset (Bool × Fin m → Bool) := by
  classical
  exact Finset.univ.filter (fun b ↦ ∃ v, ∀ i, (b i = true ↔ rowPasses θ (y i) v))

theorem pairedPassPatterns_card_le {θ : ℝ} (hθ : 0 ≤ θ) (y : Bool × Fin m → AugmentedRow q M) :
    (pairedPassPatterns θ y).card ≤ faceCapacity (4*M*m) q := by
  classical
  let J := (Bool × Fin m) × Fin M × Bool
  have hJ : Fintype.card J = 4*M*m := by simp [J, Fintype.card_prod]; ring
  let e := Fintype.equivFinOfCardEq hJ
  let g (a : RowVector q) : RowVector q →ₗ[ℝ] ℝ := (innerSL ℝ a).toLinearMap
  let L (j : J) := if j.2.2 then g (y j.1).1 - θ • g ((y j.1).2 j.2.1)
                               else g (y j.1).1 + θ • g ((y j.1).2 j.2.1)
  let T (i : Fin (4*M*m)) := L (e.symm i)
  have heval (i : Bool × Fin m) (v : RowVector q) :
      rowPasses θ (y i) v ↔ ∀ j : Fin M, ∀ s : Bool, ternarySign (T (e (i,j,s)) v) ≠ 0 := by
    rw [rowPasses_iff_forms hθ]
    simp only [T, Equiv.symm_apply_apply, ← nonneg_iff_ternarySign_ne_zero]
    constructor
    · intro h j s
      cases s
      · simpa [L,g,real_inner_comm v] using (h j).2
      · simpa [L,g,real_inner_comm v] using (h j).1
    · intro h j
      exact ⟨by simpa [L,g,real_inner_comm v] using h j true, by simpa [L,g,real_inner_comm v] using h j false⟩
  let decode (b : Fin (4*M*m) → Fin 3) (i : Bool × Fin m) :=
    decide (∀ j : Fin M, ∀ s : Bool, b (e (i,j,s)) ≠ 0)
  have hsub : pairedPassPatterns θ y ⊆ (facePatterns T).image decode := by
    intro b hb
    obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hb).2
    let a (i) := ternarySign (T i v)
    refine Finset.mem_image.mpr ⟨a,mem_facePatterns.mpr ⟨v,fun _ ↦ rfl⟩,?_⟩
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decode, decide_eq_true_eq, a]
    exact (heval i v).symm.trans (hv i).symm
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (by simpa [finrank_euclideanSpace_fin] using facePatterns_card_le _ T))

end LastIterate.Signs
