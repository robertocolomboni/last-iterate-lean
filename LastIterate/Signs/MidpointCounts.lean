module

public import LastIterate.Signs.PrefixEstimates

/-! # Counting successes in the two midpoint cases -/
public section
namespace LastIterate.Signs

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

@[expose] def middleIndex (r : ℕ) := (r-1)/2

@[expose] def lateIndex (r : ℕ) (i : Fin (r-middleIndex r)) : Fin r :=
  ⟨middleIndex r+i.val,by have := i.isLt; unfold middleIndex at *; omega⟩

theorem lateIndex_injective (r : ℕ) : Function.Injective (lateIndex r) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h) : i.val=j.val)

variable {q r L : ℕ} {Ω : Type*}
namespace SignDates
variable (d : SignDates L r) {X : ℕ → Ω → RowVector q} {μ : Measure (RowVector q)} [IsProbabilityMeasure μ]

@[expose] noncomputable def goodDates (X : ℕ → Ω → RowVector q) (ω : Ω)
    (v : RowVector q) (b : ℝ) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun j ↦ -b ≤ ⟪v,prefixValue X (d.date (j.val+1)) ω⟫)

theorem mem_goodDates {ω : Ω} {v : RowVector q} {b : ℝ} {i : Fin r} :
    i ∈ d.goodDates X ω v b ↔ -b ≤ ⟪v,prefixValue X (d.date (i.val+1)) ω⟫ := by
  simp [goodDates]

/-- Count the late passing rows; each maps either into the exceptional dates
or into a true successful prefix date. -/
theorem large_midpoint_count (hL : 8 ≤ L) (hiμ : Integrable id μ) (hc : (∫ x, x ∂μ)=0)
    (v : RowVector q) (ω : Ω) (u : Fin r → ℝ)
    (hu : ∀ i, |⟪v,d.blockValue X i.val ω⟫| = u i * projectedMoment μ v (d.len i))
    {g p C₀ : ℝ} (hg : 0 ≤ g) (hp : 0 ≤ p) (hLg : 128 ≤ g*L)
    (hLp : C₀ ≤ (p/16)*Real.log L)
    (hpot : (∑ i, Real.log (max 1 (u i))) ≤ C₀*r)
    (T : Finset (Fin (r-middleIndex r))) (hT : p*(r-middleIndex r:ℕ)/4 ≤ (T.card:ℝ))
    (hpass : ∀ i ∈ T, g*projectedMoment μ v (d.len (lateIndex r i)) ≤ ⟪v,d.blockValue X (lateIndex r i).val ω⟫) :
    p*r/16 ≤ ((d.goodDates X ω v 1).card:ℝ) := by
  classical
  let G := d.goodDates X ω v 1
  let B := exceptionalDates (L:ℝ) u
  have ht : T.card ≤ (B ∪ G).card := by
    apply Finset.card_le_card_of_injOn (lateIndex r) _ (lateIndex_injective r).injOn
    intro i hi
    by_cases hh : lateIndex r i ∈ B
    · exact Finset.mem_union_left _ hh
    · have h := d.regular_passing_nonnegative hL hiμ hc v ω u hu hg hLg hh (hpass i hi)
      exact Finset.mem_union_right _ (d.mem_goodDates.mpr (le_trans (by norm_num) h))
  have hcard : (T.card:ℝ) ≤ B.card+G.card := by exact_mod_cast ht.trans (Finset.card_union_le ..)
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < L by omega) : (1:ℝ) < L)
  have hB : (B.card:ℝ) ≤ p*r/16 := by
    apply (mul_le_mul_iff_left₀ hlog).mp
    calc
      _ ≤ C₀*r := (exceptionalDates_charge (by exact_mod_cast (show 1<L by omega)) u).trans hpot
      _ ≤ ((p/16)*Real.log L)*r := mul_le_mul_of_nonneg_right hLp (Nat.cast_nonneg _)
      _ = _ := by ring
  have hhalf : r ≤ 2*(r-middleIndex r) := by unfold middleIndex; omega
  have hr : (r:ℝ) ≤ 2*((r-middleIndex r:ℕ):ℝ) := by exact_mod_cast hhalf
  change _ ≤ (G.card:ℝ)
  linarith only [hT,hB,hcard,mul_le_mul_of_nonneg_left hr hp]

/-- The first floor(ceil(r/2)/2) dates are all successful when the midpoint
block has small scale. There are at least r/8 for r>=8. -/
theorem small_midpoint_count (hL : 8 ≤ L) (hiμ : Integrable id μ) (hc : (∫ x, x ∂μ)=0)
    (v : RowVector q) (ω : Ω) (u : Fin r → ℝ)
    (hu : ∀ i, |⟪v,d.blockValue X i.val ω⟫| = u i * projectedMoment μ v (d.len i))
    {C₀ : ℝ} (hC : 0 ≤ C₀) (hlog : 2*(C₀+32) ≤ Real.log L)
    (hpot : (∑ i, Real.log (max 1 (u i))) ≤ C₀*r) (hr : 8 ≤ r)
    (hmid : projectedMoment μ v (d.len (middleIndex r)) < 1) :
    (r:ℝ)/8 ≤ ((d.goodDates X ω v 1).card:ℝ) := by
  let n := (middleIndex r+1)/2
  let h : Fin r := ⟨middleIndex r,by unfold middleIndex; omega⟩
  have hn : n ≤ r := by dsimp [n,middleIndex]; omega
  have hcnt : n ≤ (d.goodDates X ω v 1).card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ) (t := d.goodDates X ω v 1)
      (Fin.castLE hn) (fun (i : Fin n) _ ↦ by
        have hi := i.isLt
        change i.val < (middleIndex r+1)/2 at hi
        have hle : i.val ≤ h.val := by dsimp [h,middleIndex] at *; omega
        have hsep : r ≤ 4*(h.val-i.val) := by dsimp [h,middleIndex] at *; omega
        have he := d.early_small_prefix hL hiμ hc v ω u hu hC hlog hpot (j := i.castLE hn) (h := h) hle hsep hmid
        exact d.mem_goodDates.mpr (abs_le.mp he).1)
      (show Function.Injective (Fin.castLE hn) from fun _ _ he ↦ Fin.ext (congrArg (fun j : Fin r ↦ j.val) he)).injOn
    simpa using h
  have h8 : r ≤ 8*n := by dsimp [n,middleIndex]; omega
  have he : (r:ℝ) ≤ 8*((d.goodDates X ω v 1).card:ℝ) := by exact_mod_cast h8.trans (Nat.mul_le_mul_left 8 hcnt)
  linarith only [he]

end SignDates
end LastIterate.Signs
