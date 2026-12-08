module

public import LastIterate.Signs.DateGeometry
public import LastIterate.Signs.Win

/-! # The actual date sums and their latest blocks -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

variable {Ω E : Type*}

@[expose] noncomputable def prefixValue [AddCommMonoid E] (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  ∑ i ∈ Finset.range n, X i ω

namespace SignDates
variable {L r : ℕ} (d : SignDates L r)

@[expose] noncomputable def blockValue [AddCommMonoid E] (X : ℕ → Ω → E) (i : ℕ) (ω : Ω) : E :=
  ∑ j : Fin (d.len i), X (d.date i+j.val) ω

theorem prefix_add_block [AddCommMonoid E] (hL : 2 ≤ L) (X : ℕ → Ω → E)
    {i : ℕ} (hi : i < r) (ω : Ω) :
    prefixValue X (d.date (i+1)) ω = prefixValue X (d.date i) ω + d.blockValue X i ω := by
  unfold prefixValue blockValue
  rw [← d.date_add_len hL hi, Finset.sum_range_add, Fin.sum_univ_eq_sum_range (fun j ↦ X (d.date i+j) ω)]

theorem prefix_blocks_sum [AddCommMonoid E] (hL : 2 ≤ L) (X : ℕ → Ω → E)
    {i : ℕ} (hi : i ≤ r) (ω : Ω) :
    prefixValue X (d.date i) ω = ∑ j ∈ Finset.range i, d.blockValue X j ω := by
  induction i with
  | zero => simp [d.date_zero,prefixValue]
  | succ i ih => rw [d.prefix_add_block hL X hi ω, ih (by omega), Finset.sum_range_succ]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q N : ℕ} {X : ℕ → Ω → RowVector q} {μ : Measure (RowVector q)} [IsProbabilityMeasure μ]

private def blockIndex (hL : 2 ≤ L) (hN : d.date r ≤ N) (i : Fin r) (j : Fin (d.len i)) : Fin N :=
  ⟨d.date i+j.val,by
    have h1 := d.date_add_len hL i.isLt
    have h2 := d.date_mono hL (i := i.val+1) (j := r) i.isLt (le_refl _)
    have h3 := j.isLt
    omega⟩

private theorem blockIndex_injective (hL : 2 ≤ L) (hN : d.date r ≤ N) :
    Function.Injective (Sigma.uncurry (d.blockIndex hL hN)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have he' : d.date i + a.val = d.date j + b.val := congrArg Fin.val he
  have hbnd (k : Fin r) (x : Fin (d.len k)) : d.date k + x.val < d.date (k.val+1) := by
    rw [← d.date_add_len hL k.isLt]
    exact Nat.add_lt_add_left x.isLt _
  have hij : i = j := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · have h1 := d.date_mono hL (i := i.val+1) (j := j.val) h j.isLt.le
      have h2 := hbnd i a
      omega
    · exact Fin.ext h
    · have h1 := d.date_mono hL (i := j.val+1) (j := i.val) h i.isLt.le
      have h2 := hbnd j b
      omega
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel he'))

/-- Each disjoint row consists of precisely the corresponding original
observations. Independence is proven for these rows, not postulated. -/
theorem independent_date_blocks (hL : 2 ≤ L) (hN : d.date r ≤ N)
    (hI : iIndepFun (fun a : Fin N ↦ X a.val) P) (hl : ∀ a : Fin N, HasLaw (X a.val) μ P) :
    iIndepFun (fun i : Fin r ↦ d.blockValue X i.val) P := by
  have h := iid_grouped_rows hI hl (fun i : Fin r ↦ d.len i) (d.blockIndex hL hN) (d.blockIndex_injective hL hN)
  exact h.comp (fun (i : Fin r) (u : Fin (d.len i) → RowVector q) ↦ ∑ j, u j) (fun _ ↦ by fun_prop)

private theorem single_indices_injective (hL : 2 ≤ L) (hN : d.date r ≤ N) (i : Fin r) :
    Function.Injective (d.blockIndex hL hN i) := by
  intro a b hab
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab) : a.val = b.val)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem integrable_blockValue (hL : 2 ≤ L) (hN : d.date r ≤ N)
    (hl : ∀ a : Fin N, HasLaw (X a.val) μ P) (hi : Integrable id μ) (i : Fin r) :
    Integrable (d.blockValue X i) P :=
  integrable_finsetSum _ (fun j _ ↦ (hl (d.blockIndex hL hN i j)).integrable hi)

theorem projectionMass_blockValue (hL : 2 ≤ L) (hN : d.date r ≤ N)
    (hI : iIndepFun (fun a : Fin N ↦ X a.val) P) (hl : ∀ a : Fin N, HasLaw (X a.val) μ P)
    (i : Fin r) (v : RowVector q) :
    projectionMass P (d.blockValue X i.val) v = projectedMoment μ v (d.len i) :=
  projectedMoment_eq_of_iid (Y := fun j ↦ X (d.blockIndex hL hN i j).val)
    (hI.precomp (d.single_indices_injective hL hN i)) (fun j ↦ hl (d.blockIndex hL hN i j)) v

/-- The normalized cap is enough for the one-sided fluctuation estimate;
in particular it follows when the essential supremum equals one. -/
theorem blockValue_win (hL : 2 ≤ L) (hN : d.date r ≤ N)
    (hI : iIndepFun (fun a : Fin N ↦ X a.val) P) (hl : ∀ a : Fin N, HasLaw (X a.val) μ P)
    (hi : Integrable id μ) (hc : (∫ x, x ∂μ)=0) (i : Fin r) (v : RowVector q)
    (hcap : ∀ᵐ x ∂μ, ⟪v,x⟫ ≤ 1) (hbig : 1 ≤ projectedMoment μ v (d.len i)) :
    (1/384:ℝ) ≤ P.real {ω | (1/4:ℝ)*projectionMass P (d.blockValue X i) v ≤ ⟪v,d.blockValue X i ω⟫} := by
  let L₀ := innerSL ℝ v
  let ν := μ.map L₀
  have hL₀ : MeasurePreserving L₀ μ ν := ⟨L₀.continuous.measurable,rfl⟩
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hL₀.aemeasurable).mpr inferInstance
  have hint : Integrable id ν := (hL₀.integrable_comp aestronglyMeasurable_id).mp (L₀.integrable_comp hi)
  have hc' : (∫ t : ℝ, t ∂ν) = 0 := by
    rw [← hL₀.hasLaw.integral_eq]
    simpa only [id_eq,hc,map_zero] using L₀.integral_comp_comm hi
  have hcap' : ∀ᵐ t : ℝ ∂ν, t ≤ 1 :=
    (ae_map_iff hL₀.aemeasurable (measurableSet_le measurable_id measurable_const)).mpr hcap
  let Z (j : Fin (d.len i)) := X (d.blockIndex hL hN i j).val
  have hZ : iIndepFun Z P := hI.precomp (d.single_indices_injective hL hN i)
  have hp := (hZ.comp (fun _ ↦ L₀) (fun _ ↦ L₀.continuous.measurable)).hasLaw_pi
    (fun j ↦ hL₀.comp_hasLaw (hl (d.blockIndex hL hN i j)))
  have he := hp.measureReal_eq (p := fun u : Fin (d.len i) → ℝ ↦ blockAbs ν (d.len i)/4 ≤ ∑ j, u j)
    (measurableSet_le measurable_const (by fun_prop))
  rw [d.projectionMass_blockValue hL hN hI hl i v, show (1/4:ℝ)*projectedMoment μ v (d.len i) =
    blockAbs ν (d.len i)/4 by change (1/4:ℝ)*blockAbs ν (d.len i) = _; ring]
  simp only [Function.comp_apply, L₀, innerSL_apply_apply, ← inner_sum] at he
  exact (sign_win_scalar hint hc' hcap' hbig).trans_eq he.symm

end SignDates
end LastIterate.Signs
