module

public import LastIterate.Tracking.Stopped
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A conditional Gaussian tail yields conditional moments of order √p.
Finite levels suffice for any essentially bounded variable; the final
constant does not depend on its essential bound. -/

public section
namespace LastIterate
open Set Filter MeasureTheory Real

private theorem geometric_half_le (N : ℕ) : ∑ j ∈ Finset.range N, (1/2:ℝ)^j ≤ 2 := by
  have he (n : ℕ) : ∑ j ∈ Finset.range n, (1/2:ℝ)^j + 2*(1/2:ℝ)^n = 2 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  linarith [he N, show 0 ≤ (1/2:ℝ)^N by positivity]

/-- Conditional moment bound with the explicit tracking-tail constants.
The bound M is used only to make the layer argument finite and disappears
from the conclusion; no moment or density assumption is made. -/
theorem condExp_moment_of_tracking_tail {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {U : Ω → ℝ} (hU : Measurable U) (hpos : ∀ ω, 0 ≤ U ω)
    {M : ℝ} (hM : ∀ᵐ ω ∂P, U ω ≤ M)
    (htail : ∀ a : ℝ, 4 ≤ a →
      P[({ω | a ≤ U ω}.indicator (fun _ ↦ (1:ℝ))) | m] ≤ᵐ[P] fun _ ↦ exp (-(9/512)*a^2))
    {p : ℝ} (hp : 2 ≤ p) :
    P[fun ω ↦ (U ω)^p | m] ≤ᵐ[P] fun _ ↦ (32*sqrt p)^p := by
  let d := 16*sqrt p
  have hp' : 0 < p := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by
    have h := Real.one_le_sqrt.mpr (show 1 ≤ p by linarith)
    dsimp [d]
    linarith
  let t (j : ℕ) := d*sqrt j
  let w (j : ℕ) := d^p*exp (p*j/2)
  let S (j : ℕ) := {ω | t j ≤ U ω}
  let Y (j : ℕ) := w j • (S j).indicator (fun _ ↦ (1:ℝ))
  have hw (j) : 0 ≤ w j := mul_nonneg (rpow_nonneg hd.le _) (exp_pos _).le
  have hs (j) : MeasurableSet (S j) := measurableSet_le measurable_const hU
  have hYi (j) : Integrable (Y j) P := ((integrable_const (1:ℝ)).indicator (hs j)).smul _
  have hYpos (j) (ω) : 0 ≤ Y j ω := by
    by_cases hh : ω ∈ S j <;> simp [Y, hh, hw]
  have hupper (j : ℕ) : (t (j+1))^p ≤ w j := by
    have h₁ : sqrt ((j:ℝ)+1) ≤ exp (j/2) := by rw [exp_half]; exact sqrt_le_sqrt (add_one_le_exp _)
    have h₂ := rpow_le_rpow (show 0 ≤ t (j+1) by dsimp [t]; positivity)
      (show t (j+1) ≤ d*exp (j/2) by
        simpa [t] using mul_le_mul_of_nonneg_left h₁ hd.le) hp'.le
    refine h₂.trans_eq ?_
    rw [mul_rpow hd.le (exp_pos _).le, ← exp_mul]
    dsimp [w]
    ring_nf
  have hterm (j : ℕ) : P[Y j | m] ≤ᵐ[P] fun _ ↦ d^p*(1/2:ℝ)^j := by
    by_cases hj : j = 0
    · subst j
      have hS : S 0 = univ := eq_univ_iff_forall.mpr fun ω ↦ by simpa [S,t] using hpos ω
      have hY : Y 0 = fun _ ↦ d^p := by funext ω; simp [Y, w, hS]
      rw [hY, condExp_const hm]
      exact Filter.Eventually.of_forall (fun _ ↦ by simp)
    · have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      have hroot := one_le_sqrt.mpr hj'
      have hts : 4 ≤ t j := by
        have h := one_le_sqrt.mpr (show 1 ≤ p by linarith)
        have h1 : d ≤ t j := le_mul_of_one_le_right hd.le hroot
        dsimp [d] at h1
        linarith
      have ht2 : (t j)^2 = 256*p*j := by
        dsimp [t,d]
        rw [mul_pow, mul_pow, sq_sqrt hp'.le, sq_sqrt (by positivity)]
        ring
      have hc := condExp_smul (μ := P) (w j) ((S j).indicator (fun _ ↦ (1:ℝ))) m
      filter_upwards [hc, htail (t j) hts] with ω hω htailω
      change P[w j • (S j).indicator (fun _ ↦ (1:ℝ)) | m] ω ≤ _
      rw [hω]
      refine (mul_le_mul_of_nonneg_left htailω (hw j)).trans ?_
      change (d^p*exp (p*j/2))*exp (-(9/512)*(t j)^2) ≤ _
      rw [mul_assoc, ← exp_add, ht2]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hd.le _)
      calc exp (p*j/2 + -(9/512)*(256*p*j)) ≤ exp ((j:ℝ)*(-1)) := by
              apply exp_le_exp.mpr
              nlinarith [mul_nonneg (show 0 ≤ p-1 by linarith) (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
           _ ≤ (1/2:ℝ)^j := by
              rw [exp_nat_mul]
              apply pow_le_pow_left₀ (exp_pos _).le
              rw [exp_neg, one_div]
              exact (inv_le_inv₀ (exp_pos (1:ℝ)) (by norm_num : (0:ℝ)<2)).mpr
                (by linarith [add_one_le_exp (1:ℝ)])
  obtain ⟨N,hN⟩ := exists_nat_ge ((max M 1)^2)
  have hcap : M ≤ t (N+1) := by
    have hx := sqrt_le_sqrt (show (max M 1)^2 ≤ ((N+1:ℕ):ℝ) by push_cast; linarith)
    rw [sqrt_sq (by positivity)] at hx
    exact (le_max_left _ _).trans (hx.trans (le_mul_of_one_le_left (sqrt_nonneg _) hd1))
  have hdom (n : ℕ) (ω : Ω) (hu : U ω ≤ t (n+1)) :
      (U ω)^p ≤ ∑ j ∈ Finset.range (n+1), Y j ω := by
    induction n with
    | zero =>
      have h₀ : ω ∈ S 0 := by simpa [S,t] using hpos ω
      simpa [Y,h₀,w] using (rpow_le_rpow (hpos ω) hu hp'.le).trans (hupper 0)
    | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases hlow : U ω ≤ t (n+1)
      · exact le_add_of_le_of_nonneg (ih hlow) (hYpos _ _)
      · have hh : ω ∈ S (n+1) := le_of_not_ge hlow
        have hu' := (rpow_le_rpow (hpos ω) hu hp'.le).trans (hupper (n+1))
        have hsum := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (n+1)) ↦ hYpos j ω)
        simpa [Y, hh] using (le_add_of_nonneg_of_le hsum hu')
  have hUi : Integrable (fun ω ↦ (U ω)^p) P := by
    apply (integrable_const ((max M 1)^p)).mono' (hU.pow_const p).aestronglyMeasurable
    filter_upwards [hM] with ω hω
    rw [Real.norm_of_nonneg (rpow_nonneg (hpos ω) _)]
    exact rpow_le_rpow (hpos ω) (hω.trans (le_max_left _ _)) hp'.le
  let s := Finset.range (N+1)
  have hmj : (fun ω ↦ (U ω)^p) ≤ᵐ[P] ∑ j ∈ s, Y j := by
    filter_upwards [hM] with ω hω
    simpa [s, Finset.sum_apply] using hdom N ω (hω.trans hcap)
  have hmono := condExp_mono (m := m) hUi (integrable_finsetSum' s (fun j _ ↦ hYi j)) hmj
  filter_upwards [hmono, condExp_finsetSum (μ := P) (s := s) (fun j _ ↦ hYi j) m,
    ae_all_iff.mpr hterm] with ω h₁ h₂ h₃
  rw [h₂, Finset.sum_apply] at h₁
  refine h₁.trans ((Finset.sum_le_sum (fun j (_ : j ∈ s) ↦ h₃ j)).trans ?_)
  rw [← Finset.mul_sum]
  calc d^p * ∑ j ∈ s, (1/2:ℝ)^j ≤ d^p*2 :=
         mul_le_mul_of_nonneg_left (geometric_half_le _) (rpow_nonneg hd.le _)
       _ ≤ (32*sqrt p)^p := by
         have hh : (2:ℝ) ≤ 2^p := by
           simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ p by linarith)
         convert (mul_le_mul_of_nonneg_left hh (rpow_nonneg hd.le _)) using 1
         rw [← mul_rpow hd.le (by norm_num : (0:ℝ) ≤ 2)]
         congr 1
         dsimp [d]
         ring

end LastIterate
