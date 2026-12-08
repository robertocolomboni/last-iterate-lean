module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two orders of composition in the scalar cyclic comparison -/

public section
namespace LastIterate.Rotation
open Set
open Fin.NatCast
variable {n : ℕ} [NeZero n] {E : Type*}

/-- Traverse consecutive indices, applying the initial index first. -/
@[expose] def forward (B : Fin n → E → E) (i : Fin n) : ℕ → E → E
  | 0, x => x
  | k+1, x => B (i + (k : Fin n)) (forward B i k x)

/-- Apply the same list of maps in the opposite order: index i acts last. -/
@[expose] def backward (P : Fin n → E → E) (i : Fin n) : ℕ → E → E
  | 0, x => x
  | k+1, x => P i (backward P (i+1) k x)

theorem forward_head (B : Fin n → E → E) (i : Fin n) (k : ℕ) (x : E) :
    forward B i (k+1) x = forward B (i+1) k (B i x) := by
  induction k with
  | zero => simp [forward]
  | succ k ih =>
    change B (i + ((k+1 : ℕ) : Fin n)) (forward B i (k+1) x) =
      B (i+1+(k : Fin n)) (forward B (i+1) k (B i x))
    rw [ih, Nat.cast_succ]
    simp [add_assoc, add_comm (1 : Fin n)]

theorem forward_backward (B P : Fin n → E → E) (h : ∀ i x, B i (P i x) = x)
    (i : Fin n) (k : ℕ) (x : E) : forward B i k (backward P i k x) = x := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [forward_head, backward, h, ih]

/-- One complete circuit of the expanding inverse maps. -/
@[expose] def round (B : Fin n → E → E) (i : Fin n) := forward B i n

theorem round_conjugacy (B : Fin n → E → E) (i : Fin n) (x : E) :
    round B (i+1) (B i x) = B i (round B i x) := by
  rw [round, ← forward_head, forward]
  simp [round]

/-- Quantitative expansion used for the smooth, strongly convex losses.
The modulus is common only over the finite family under consideration. -/
@[expose] def Expands (δ : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → (1+δ)*(y-x) ≤ B y - B x

theorem Expands.noncontract {δ : ℝ} {B : ℝ → ℝ} (h : Expands δ B) (hδ : 0 ≤ δ)
    {x y : ℝ} (hxy : x ≤ y) : y-x ≤ B y - B x := by
  have := h hxy
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr hxy)]

theorem Expands.mono {δ : ℝ} {B : ℝ → ℝ} (h : Expands δ B) (hδ : 0 ≤ δ) :
    Monotone B := fun _ _ hxy ↦ by linarith [h.noncontract hδ hxy]

theorem Expands.displacement_mono {δ : ℝ} {B : ℝ → ℝ} (h : Expands δ B) (hδ : 0 ≤ δ) :
    Monotone (fun x ↦ B x - x) := fun _ _ hxy ↦ by linarith [h.noncontract hδ hxy]

theorem continuous_forward (B : Fin n → ℝ → ℝ) (hc : ∀ i, Continuous (B i))
    (i : Fin n) (k : ℕ) : Continuous (forward B i k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact (hc _).comp ih

theorem forward_noncontract {δ : ℝ} (hδ : 0 ≤ δ) {B : Fin n → ℝ → ℝ}
    (hB : ∀ i, Expands δ (B i)) (i : Fin n) (k : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    y-x ≤ forward B i k y - forward B i k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact ih.trans ((hB _).noncontract hδ (by linarith : forward B i k x ≤ forward B i k y))

theorem expands_round {δ : ℝ} (hδ : 0 ≤ δ) {B : Fin n → ℝ → ℝ}
    (hB : ∀ i, Expands δ (B i)) (i : Fin n) : Expands δ (round B i) := by
  intro x y hxy
  have hn : (n-1)+1=n := by have := NeZero.pos n; omega
  have aux (k : ℕ) : (1+δ)*(y-x) ≤ forward B i (k+1) y - forward B i (k+1) x := by
    rw [forward_head, forward_head]
    exact ((hB i) hxy).trans (forward_noncontract hδ hB _ _ ((hB i).mono hδ hxy))
  simpa only [hn, round] using aux (n-1)

theorem Expands.strict_displacement {δ : ℝ} {B : ℝ → ℝ} (h : Expands δ B) (hδ : 0 < δ) :
    StrictMono (fun x ↦ B x - x) := fun _ _ hxy ↦ by
  nlinarith [h hxy.le, mul_pos hδ (sub_pos.mpr hxy)]

/-- Uniform expansion on the whole line gives the unique displacement
root at every level b. Existence is the intermediate value theorem. -/
theorem Expands.existsUnique_root {δ : ℝ} {B : ℝ → ℝ} (h : Expands δ B) (hδ : 0 < δ)
    (hc : Continuous B) (b : ℝ) : ∃! c, B c-c=b := by
  let R := (|b|+|B 0|+1)/δ
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR' : δ*R = |b|+|B 0|+1 := by dsimp [R]; field_simp
  have hlo : B (-R) - (-R) ≤ b := by
    have := h (show -R≤0 by linarith)
    nlinarith [le_abs_self (B 0), neg_abs_le b]
  have hhi : b ≤ B R - R := by
    have := h (show 0≤R from hR)
    nlinarith [le_abs_self b, neg_abs_le (B 0)]
  obtain ⟨c, -, hcb⟩ := intermediate_value_Icc (show -R≤R by linarith)
    (hc.sub continuous_id).continuousOn (show b ∈ Icc _ _ from ⟨hlo,hhi⟩)
  exact ⟨c, hcb, fun d hd ↦ (h.strict_displacement hδ).injective (hd.trans hcb.symm)⟩

end LastIterate.Rotation
