module

public import LastIterate.Rotation.Threshold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the upper and reflected lower threshold comparisons -/
public section
namespace LastIterate.Rotation
open Set Finset MeasureTheory
open scoped BigOperators Interval
variable {n : ℕ} [NeZero n]

/-- Integrate one derivative up to its terminal point if it lies above
the comparator. The other case contributes zero, including equality. -/
theorem cutoff_FTC {f d : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (d s) s)
    (hc : Continuous d) {u a y : ℝ} (hu : u ≤ a) (hy : y ≤ a) :
    (∫ s in u..a, (Iic y).indicator d s) = f (max u y) - f u := by
  by_cases h : u ≤ y
  · rw [max_eq_right h]
    exact (intervalIntegral.integral_indicator (f := d) (show y∈Icc u a from ⟨h,hy⟩)).trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hc.intervalIntegrable ..))
  · rw [max_eq_left (le_of_not_ge h), sub_self]
    calc
      _ = ∫ _ in u..a, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hu] at hx
        exact indicator_of_notMem (fun hy ↦ h (hx.1.trans hy)) _
      _ = 0 := by simp

omit [NeZero n] in
/-- The integral over s≥u needs only a finite interval containing the
terminal points and w. Its right side is the area of the positive triangle. -/
theorem integrate_upper {f d : Fin n → ℝ → ℝ} (hd : ∀ i s, HasDerivAt (f i) (d i s) s)
    (hc : ∀ i, Continuous (d i)) {y : Fin n → ℝ} {w : ℝ}
    (h : ∀ s, ∑ i ∈ univ.filter (fun i ↦ s ≤ y i), d i s ≤ max (w-s) 0) (u : ℝ) :
    ∑ i, (f i (max u (y i)) - f i u) ≤ (max (w-u) 0)^2/2 := by
  classical
  let a := max (max u w) (∑ i, |y i|)
  have hu : u ≤ a := (le_max_left u w).trans (le_max_left ..)
  have hw : w ≤ a := (le_max_right u w).trans (le_max_left ..)
  have hy (i : Fin n) : y i ≤ a :=
    (le_abs_self _).trans ((single_le_sum (f := fun i ↦ |y i|) (fun j _ ↦ abs_nonneg _) (mem_univ i)).trans
      (le_max_right ..))
  let q i := (Iic (y i)).indicator (d i)
  have hq i : IntervalIntegrable (q i) volume u a := intervalIntegrable_iff.mpr
    (((hc i).intervalIntegrable u a (μ := volume)).def'.indicator measurableSet_Iic)
  have triangle : (∫ s in u..a, max (w-s) 0) = (max (w-u) 0)^2/2 := by
    have heq (s : ℝ) : max (w-s) 0 = (Iic w).indicator (fun x ↦ w-x) s := by
      by_cases hs : s ≤ w
      · simp [indicator_of_mem (show s∈Iic w from hs), max_eq_left (sub_nonneg.mpr hs)]
      · simp [indicator_of_notMem (show s∉Iic w from hs), max_eq_right (sub_nonpos.mpr (le_of_not_ge hs))]
    conv_lhs => arg 1; intro s; rw [heq]
    have hder (s : ℝ) : HasDerivAt (fun x ↦ -(w-x)^2/2) (w-s) s := by
      convert! (((((hasDerivAt_id s).const_sub w).pow 2).neg).div_const 2) using 1
      simp only [id_eq]; ring
    rw [cutoff_FTC hder (continuous_const.sub continuous_id) hu hw]
    rcases le_total u w with h | h
    · simp [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
    · simp [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]
  calc
    _ = ∑ i, ∫ s in u..a, q i s := sum_congr rfl (fun i _ ↦ (cutoff_FTC (hd i) (hc i) hu (hy i)).symm)
    _ = ∫ s in u..a, ∑ i, q i s := (intervalIntegral.integral_finsetSum (fun i _ ↦ hq i)).symm
    _ ≤ ∫ s in u..a, max (w-s) 0 := by
      have hi : IntervalIntegrable (fun s ↦ ∑ i, q i s) volume u a := by
        rw [show (fun s ↦ ∑ i, q i s) = ∑ i, q i from funext (fun _ ↦ by simp)]
        exact IntervalIntegrable.sum univ (fun i _ ↦ hq i)
      apply intervalIntegral.integral_mono_on hu hi
        (((continuous_const.sub continuous_id).max continuous_const).intervalIntegrable ..)
      intro s _
      change ∑ i, q i s ≤ max (w-s) 0
      simpa only [q, Set.indicator_apply, Set.mem_Iic, sum_filter] using h s
    _ = _ := triangle

/-- Reflection conjugates the full forward compositions, at their actual
indices, to those of the reflected inverse maps. -/
theorem reflect_forward (B : Fin n → ℝ → ℝ) (i : Fin n) (k : ℕ) (x : ℝ) :
    forward (fun i v ↦ -B i (-v)) i k (-x) = -forward B i k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [forward, ih]

/-- Smooth scalar comparison, with the derivative in displacement
units (for the paper these functions are η fᵢ). -/
theorem integrate_rotation {δ : ℝ} (hδ : 0 < δ) {B f : Fin n → ℝ → ℝ}
    (hc : ∀ i, Continuous (B i)) (hB : ∀ i, Expands δ (B i))
    (hd : ∀ i s, HasDerivAt (f i) (B i s - s) s)
    {y : Fin n → ℝ} {w : ℝ} (hy : ∀ i, round B i (y i)=w) (u : ℝ) :
    ∑ i, (f i (y i)-f i u) ≤ (w-u)^2/2 := by
  classical
  have upper {C g : Fin n → ℝ → ℝ} {z : Fin n → ℝ} {v : ℝ}
      (hC : ∀ i, Continuous (C i)) (hexp : ∀ i, Expands δ (C i))
      (hg : ∀ i s, HasDerivAt (g i) (C i s-s) s)
      (hz : ∀ i, round C i (z i)=v) (a : ℝ) :
      ∑ i, (g i (max a (z i))-g i a) ≤ (max (v-a) 0)^2/2 := by
    apply integrate_upper hg (fun i ↦ (hC i).sub continuous_id) _ a
    intro s
    have hiff (i : Fin n) : round C i s ≤ v ↔ s ≤ z i := by
      have hm : StrictMono (round C i) := fun x y h ↦ by
        linarith [((expands_round hδ.le hexp i).noncontract hδ.le h.le)]
      rw [← hz i, hm.le_iff_le]
    simpa only [hiff] using scalar_rotation_threshold hδ hC hexp v s
  have hup := upper hc hB hd hy u
  let C i (s : ℝ) := -B i (-s)
  have hC (i : Fin n) : Continuous (C i) := ((hc i).comp continuous_neg).neg
  have hexp (i : Fin n) : Expands δ (C i) := by
    intro x y h
    have := (hB i) (neg_le_neg h)
    dsimp [C]
    linarith
  have hrefl (i : Fin n) (s : ℝ) : HasDerivAt (fun x ↦ f i (-x)) (C i s-s) s := by
    convert! (hd i (-s)).comp s (hasDerivAt_neg s) using 1
    dsimp [C]; ring
  have hz (i : Fin n) : round C i (-y i) = -w := (reflect_forward B i n (y i)).trans (congrArg Neg.neg (hy i))
  have hlo := upper hC hexp hrefl hz (-u)
  have hjoin (i : Fin n) : (f i (max u (y i))-f i u) +
      (f i (-max (-u) (-y i)) - f i (- -u)) = f i (y i) - f i u := by
    rcases le_total u (y i) with h | h
    · simp [max_eq_right h, max_eq_left (neg_le_neg h)]
    · simp [max_eq_left h, max_eq_right (neg_le_neg h)]
  rw [← sum_congr rfl (fun i _ ↦ hjoin i), sum_add_distrib]
  have hsum := add_le_add hup hlo
  refine hsum.trans_eq ?_
  rcases le_total w u with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

end LastIterate.Rotation
