module
public import LastIterate.Dimension.Word
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.BigOperators.Intervals

/-! The prescribed core with a single global Borel selector, distinct
states and the sharp terminal value after the stated number of updates. -/
public section
namespace LastIterate.Dimension
open Set Real MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section
variable {k : ℕ}

@[expose] def steps (k : ℕ) := (word k).length
@[expose] def state (k t : ℕ) : CoreSpace k := finish 0 ((word k).take t)
@[expose] def label (k : ℕ) (i : Fin (steps k)) := (word k)[i.val]'i.isLt

theorem length_sum (k : ℕ) : steps k=6*∑ i ∈ Finset.range k,100^i := by
  have h (q : ℕ) (hq : q≤k) : (historyWord k q).length=∑ i ∈ Finset.range q,6*100^(k-(i+1)) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      simp only [historyWord,dite_eq_left (show q<k by omega),List.length_append,pairs_length,
        ih (by omega),Finset.sum_range_succ,repeats,Fin.val_rev]
      ring
  rw [steps,word,h _ le_rfl,← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ i ∈ Finset.range k,100^(k-1-i) := Finset.sum_congr rfl (fun _ _ ↦ by congr 1; omega)
    _ = _ := Finset.sum_range_reflect (fun i ↦ (100:ℕ)^i) k

theorem steps_formula (k : ℕ) : 33*steps k=2*(100^k-1) := by
  have h (q : ℕ) : 99*(∑ i ∈ Finset.range q,100^i)+1=100^q := by
    induction q with
    | zero => simp
    | succ q ih => rw [Finset.sum_range_succ,pow_succ]; omega
  rw [length_sum]; have := h k; omega

theorem prefix_update (x : CoreSpace k) (p : List (Index k)) (i : ℕ) (hi : i<p.length) :
    finish x (p.take (i+1))=finish x (p.take i)-direction p[i] ∧
    (supported x p → value (finish x (p.take i))=⟪direction p[i],finish x (p.take i)⟫_ℝ) := by
  induction p generalizing x i with
  | nil => simp at hi
  | cons v p ih =>
    cases i with
    | zero => exact ⟨rfl,fun h ↦ h.1⟩
    | succ i => exact ⟨(ih (x-direction v) i (by simpa using hi)).1,
      fun h ↦ (ih (x-direction v) i (by simpa using hi)).2 h.2⟩

theorem state_update (i : Fin (steps k)) : state k (i.val+1)=state k i.val-direction (label k i) ∧
    value (state k i.val)=⟪direction (label k i),state k i.val⟫_ℝ := by
  have h := prefix_update 0 (word k) i.val i.isLt
  exact ⟨h.1,h.2 (word_supported k)⟩

theorem state_zero (k : ℕ) : state k 0=0 := rfl
theorem terminal_value (k : ℕ) : value (state k (steps k))=k/4 := by
  simpa only [state,steps,List.take_length] using word_value k

theorem state_injective (k : ℕ) : Function.Injective (fun t : Fin (steps k+1) ↦ state k t.val) := by
  let B := basisOfLinearIndependentOfCardEqFinrank' direction (dir_indep (k := k)) finrank_euclideanSpace.symm
  have hb (i : Index k) : B i=direction i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ..) i
  have hsum (i : Index k) : B.sumCoords (direction i)=1 := by rw [← hb,B.sumCoords_self_apply]
  have hclock (i : ℕ) (hi : i≤steps k) : B.sumCoords (state k i)=-(i:ℝ) := by
    induction i with
    | zero => simp [state_zero]
    | succ i ih =>
      rw [(state_update (k := k) ⟨i,by omega⟩).1,map_sub,hsum,ih (by omega),Nat.cast_add_one]
      ring
  intro i j he
  have h := congrArg B.sumCoords he
  rw [hclock i.val (by omega),hclock j.val (by omega),neg_inj] at h
  exact Fin.ext (Nat.cast_injective (R := ℝ) h)

theorem state_bound (k t : ℕ) (ht : t≤steps k) : ‖state k t‖≤sqrt (steps k) := by
  have hsq (s : ℕ) (hs : s≤steps k) : ‖state k s‖^2≤s := by
    induction s with
    | zero => simp [state_zero]
    | succ s ih =>
      let i : Fin (steps k) := ⟨s,by omega⟩
      obtain ⟨hstep,hact⟩ := state_update i
      change state k (s+1)=state k s-direction (label k i) at hstep
      have hnn := (value_nonneg _).trans_eq hact
      rw [hstep,norm_sub_sq_real,real_inner_comm (direction (label k i)) (state k s),Nat.cast_add_one]
      have hnorm := directions_unit (label k i)
      nlinarith only [ih (by omega),hnn,pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
  have hs := (hsq t ht).trans (Nat.cast_le.mpr ht)
  nlinarith only [hs,sq_sqrt (Nat.cast_nonneg (α := ℝ) (steps k)),sqrt_nonneg (steps k)]

theorem plane_unit (j : Option (Index k)) : ‖plane j‖≤1 := by
  cases j with | none => simp [plane] | some j => exact directions_unit j

theorem core_selector (k : ℕ) : ∃ g : CoreSpace k → CoreSpace k, Measurable g ∧
    (∀ i : Fin (steps k),g (state k i.val)=direction (label k i)) ∧
    (∀ x,‖g x‖≤1 ∧ ∀ y,value x+⟪g x,y-x⟫_ℝ≤value y) := by
  apply exists_finite_selector plane (fun _ ↦ 0) plane_unit (fun i : Fin (steps k) ↦ state k i.val)
    (fun i ↦ some (label k i))
  · intro i j h
    exact Fin.castSucc_injective _ (state_injective k (a₁ := i.castSucc) (a₂ := j.castSucc) h)
  · intro i
    simpa only [score,plane,Option.elim_some,add_zero,value] using (state_update i).2

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
theorem dim_core (k : ℕ) :
    ConvexOn ℝ univ (value (k := k)) ∧ LipschitzWith 1 (value (k := k)) ∧
    (∀ t : ℝ, 0≤t → ∀ x : CoreSpace k,value (t • x)=t*value x) ∧
    (∀ x : CoreSpace k,value x≥0) ∧ value (0 : CoreSpace k)=0 ∧
    33*steps k=2*(100^k-1) ∧ value (state k (steps k))=k/4 ∧
    Function.Injective (fun t : Fin (steps k+1) ↦ state k t.val) ∧
    (∀ t≤steps k, ‖state k t‖≤sqrt (steps k)) ∧
    ∃ g : CoreSpace k → CoreSpace k, Measurable g ∧
      (∀ x,‖g x‖≤1 ∧ ∀ y,value x+⟪g x,y-x⟫_ℝ≤value y) ∧
      ∀ i : Fin (steps k), g (state k i.val)=direction (label k i) ∧
        state k (i.val+1)=state k i.val-g (state k i.val) := by
  obtain ⟨g,hg,ha,hs⟩ := core_selector k
  exact ⟨poly_convex _ _,poly_lip _ _ plane_unit,fun _ ht ↦ value_smul ht,value_nonneg,value_zero,steps_formula k,terminal_value k,
    state_injective k,state_bound k,g,hg,hs,fun i ↦ ⟨ha i,(state_update i).1.trans (by rw [ha i])⟩⟩

end
end LastIterate.Dimension
