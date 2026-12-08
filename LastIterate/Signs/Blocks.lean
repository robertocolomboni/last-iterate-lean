module

public import LastIterate.Signs.OptimalKhintchine
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # Symmetrization of independent scalar blocks in the proof of `sign:growth`

The block law is an arbitrary centered real probability distribution with
finite first moment. No second moment of this law is assumed. All signs used
in Khintchine are averaged *after* the pair-differences are fixed.
-/

public section
namespace LastIterate.Signs

open MeasureTheory
open scoped BigOperators

@[expose] noncomputable def blockAbs (ν : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, |∑ i, x i| ∂Measure.pi (fun _ ↦ ν)

private theorem integral_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} {T : A → B} (h : MeasurePreserving T P Q)
    {f : B → ℝ} (hf : Measurable f) : (∫ a, f (T a) ∂P) = ∫ b, f b ∂Q := by
  rw [← h.map_eq, integral_map h.aemeasurable hf.aestronglyMeasurable]

theorem centered_abs_sub_copy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable id ν) (hc : (∫ t : ℝ, t ∂ν) = 0) :
    (∫ t : ℝ, |t| ∂ν) ≤ ∫ p : ℝ × ℝ, |p.1 - p.2| ∂ν.prod ν := by
  have h₁ : Integrable (fun p : ℝ × ℝ ↦ p.1) (ν.prod ν) :=
    measurePreserving_fst.integrable_comp_of_integrable hi
  have h₂ : Integrable (fun p : ℝ × ℝ ↦ p.2) (ν.prod ν) :=
    measurePreserving_snd.integrable_comp_of_integrable hi
  have hpair : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (ν.prod ν) := (h₁.sub h₂).abs
  rw [integral_prod _ hpair]
  apply integral_mono hi.abs hpair.integral_prod_left
  intro x
  have h := norm_integral_le_integral_norm (μ := ν) (fun t : ℝ ↦ x - t)
  have hid : Integrable (fun t : ℝ ↦ t) ν := hi
  rw [integral_sub (integrable_const x) hid, hc, sub_zero] at h
  simpa [Real.norm_eq_abs] using h

private def rowFlip (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ := if b then p else p.swap

/-- A sign at each coordinate leaves the joint law of all differences
unchanged: swap the two independent copies only in coordinates with sign -1. -/
theorem symmetric_block_signs (ν : Measure ℝ) [IsProbabilityMeasure ν] {n : ℕ}
    (σ : Fin n → Bool) :
    (∫ u : Fin n → ℝ × ℝ, |signedSum (fun i ↦ (u i).1 - (u i).2) σ|
      ∂Measure.pi (fun _ ↦ ν.prod ν)) =
    ∫ u : Fin n → ℝ × ℝ, |∑ i, ((u i).1 - (u i).2)| ∂Measure.pi (fun _ ↦ ν.prod ν) := by
  have hf (i : Fin n) : MeasurePreserving (rowFlip (σ i)) (ν.prod ν) (ν.prod ν) := by
    cases σ i
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  let f (u : Fin n → ℝ × ℝ) := |∑ i, ((u i).1 - (u i).2)|
  have hm : Measurable f := by dsimp [f]; fun_prop
  have he := integral_preserving (measurePreserving_pi _ _ hf) hm
  refine (integral_congr_ae (Filter.Eventually.of_forall (fun u ↦ ?_))).trans he
  apply congrArg abs
  apply Finset.sum_congr rfl
  intro i _
  cases hb : σ i <;> simp [rowFlip, sign, hb]

private theorem cauchy_khintchine {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, |x i|) ≤ (2 * Real.sqrt n) * (𝔼 σ, |signedSum x σ|) := by
  have hroot := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hroot
  have hk := mul_le_mul_of_nonneg_left (l1_khintchine_two_of_optimal x) (Real.sqrt_nonneg (n : ℝ))
  linarith only [hroot, hk]

/-- The block comparison in the displayed chain of the manuscript:
`sqrt(h) E|B| ≤ 4 E|sum_i B_i|`. Here all i.i.d. block copies are explicitly
realized on the finite product of their common law. -/
theorem centered_block_growth (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) {n : ℕ} (hn : 0 < n) :
    Real.sqrt n * (∫ t : ℝ, |t| ∂ν) ≤ 4 * blockAbs ν n := by
  let P := Measure.pi (fun _ : Fin n ↦ ν.prod ν)
  let Q := Measure.pi (fun _ : Fin n ↦ ν)
  let d (u : Fin n → ℝ × ℝ) (i : Fin n) := (u i).1 - (u i).2
  let A (σ : Fin n → Bool) (u : Fin n → ℝ × ℝ) := |signedSum (d u) σ|
  let B (u : Fin n → ℝ × ℝ) := |∑ i, d u i|
  have heval (i : Fin n) : MeasurePreserving (Function.eval i) P (ν.prod ν) :=
    measurePreserving_eval _ i
  have hfst (i : Fin n) : Integrable (fun u : Fin n → ℝ × ℝ ↦ (u i).1) P :=
    (measurePreserving_fst.comp (heval i)).integrable_comp_of_integrable hi
  have hsnd (i : Fin n) : Integrable (fun u : Fin n → ℝ × ℝ ↦ (u i).2) P :=
    (measurePreserving_snd.comp (heval i)).integrable_comp_of_integrable hi
  have hid (i : Fin n) : Integrable (fun u ↦ d u i) P := (hfst i).sub (hsnd i)
  have hiA (σ : Fin n → Bool) : Integrable (A σ) P :=
    (integrable_finsetSum Finset.univ (fun i _ ↦ (hid i).const_mul (sign (σ i)))).abs
  have hiB : Integrable B P := (integrable_finsetSum Finset.univ (fun i _ ↦ hid i)).abs
  have hiMean : Integrable (fun u ↦ 𝔼 σ, A σ u) P := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum Finset.univ (fun σ _ ↦ hiA σ)).div_const _
  have hsign : (∫ u, (𝔼 σ, A σ u) ∂P) = ∫ u, B u ∂P := by
    simp_rw [Fintype.expect_eq_sum_div_card, integral_div,
      integral_finsetSum Finset.univ (fun σ _ ↦ hiA σ)]
    have he (σ : Fin n → Bool) : (∫ u, A σ u ∂P) = ∫ u, B u ∂P := symmetric_block_signs ν σ
    simp [he]
  have hmain := integral_mono (integrable_finsetSum Finset.univ (fun i _ ↦ (hid i).abs))
    (hiMean.const_mul (2 * Real.sqrt n)) (fun u ↦ cauchy_khintchine (d u))
  rw [integral_const_mul, hsign, integral_finsetSum Finset.univ (fun i _ ↦ (hid i).abs)] at hmain
  have hlow (i : Fin n) : (∫ t : ℝ, |t| ∂ν) ≤ ∫ u, |d u i| ∂P := by
    have he := integral_preserving (heval i) (f := fun p ↦ |p.1-p.2|) (by fun_prop)
    exact (centered_abs_sub_copy ν hi hc).trans_eq he.symm
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hlow i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hl := (integrable_finsetSum Finset.univ (fun i _ ↦ hfst i)).abs
  have hr := (integrable_finsetSum Finset.univ (fun i _ ↦ hsnd i)).abs
  have hup := integral_mono hiB (hl.add hr) (fun u ↦
    show B u ≤ |∑ i, (u i).1| + |∑ i, (u i).2| from
      by dsimp [B, d]; rw [Finset.sum_sub_distrib]; exact abs_sub _ _)
  simp only [Pi.add_apply] at hup
  rw [integral_add hl hr] at hup
  let f (v : Fin n → ℝ) := |∑ i, v i|
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hleft : MeasurePreserving (fun (p : Fin n → ℝ × ℝ) i ↦ (p i).1) P Q :=
    measurePreserving_pi _ _ (fun _ ↦ measurePreserving_fst)
  have hright : MeasurePreserving (fun (p : Fin n → ℝ × ℝ) i ↦ (p i).2) P Q :=
    measurePreserving_pi _ _ (fun _ ↦ measurePreserving_snd)
  change (∫ u, B u ∂P) ≤ (∫ u, f (fun i ↦ (u i).1) ∂P) + ∫ u, f (fun i ↦ (u i).2) ∂P at hup
  rw [integral_preserving hleft hf, integral_preserving hright hf] at hup
  change (∫ u, B u ∂P) ≤ blockAbs ν n + blockAbs ν n at hup
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hupper := mul_le_mul_of_nonneg_left hup (show 0 ≤ 2 * Real.sqrt n by positivity)
  have hchain := hsum.trans (hmain.trans hupper)
  apply (mul_le_mul_iff_right₀ hpos).mp
  nth_rw 1 [← hsqrt] at hchain
  linarith only [hchain]

end LastIterate.Signs
