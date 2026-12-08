module

public import LastIterate.Signs.RowPatterns
public import LastIterate.Signs.Rademacher
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.SubGaussian

/-! # Hoeffding estimates for the ghost sample and paired swaps -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

variable {E : Type*} [MeasurableSpace E] {m : ℕ}

/-- One independent fair coin per row. -/
@[expose] noncomputable def fairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨1/2, by norm_num⟩

instance : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance

@[expose] noncomputable def coinCube (m : ℕ) : Measure (Fin m → Bool) :=
  Measure.pi (fun _ ↦ fairCoin)

instance (m : ℕ) : IsProbabilityMeasure (coinCube m) := by unfold coinCube; infer_instance

private theorem hoeffding_centered_rows (μ : Fin m → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (X : Fin m → E → ℝ) (hX : ∀ i, Measurable (X i))
    (hb : ∀ i x, X i x ∈ Icc (-1) 1) (hc : ∀ i, (∫ x, X i x ∂μ i) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {u | t ≤ ∑ i, X i (u i)} ≤ Real.exp (-t^2/(2*m)) := by
  let P := Measure.pi μ
  have hI := iIndepFun_pi (μ := μ) (fun i ↦ (hX i).aemeasurable)
  have hunit : (‖(1 : ℝ)-(-1)‖₊ / 2)^2 = 1 := by apply NNReal.eq; norm_num
  have hs (i : Fin m) : HasSubgaussianMGF (fun u : Fin m → E ↦ X i (u i)) 1 P := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P) (X := fun u : Fin m → E ↦ X i (u i))
      ((hX i).comp (measurable_pi_apply i)).aemeasurable (Filter.Eventually.of_forall (fun u ↦ hb i (u i)))
      (show (∫ u, X i (u i) ∂P) = 0 by
        have e := measurePreserving_eval μ i
        calc
          _ = ∫ x, X i x ∂μ i := by
            rw [← e.map_eq, integral_map e.aemeasurable (hX i).aestronglyMeasurable]
          _ = _ := hc i)
    simpa only [hunit] using h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ) hI (fun i _ ↦ hs i) ht
  simpa using h

/-- The signed discrepancy for a fixed test pattern satisfies Hoeffding with
variance proxy m. No identical-law condition is needed for the rows being
exchanged, since the probability here is just over the independent coins. -/
theorem signed_exchange_tail (d : Fin m → ℝ) (hd : ∀ i, |d i| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (coinCube m).real {σ | t ≤ signedSum d σ} ≤ Real.exp (-t^2/(2*m)) := by
  let X (i : Fin m) (b : Bool) := sign b * d i
  have hc (i : Fin m) : (∫ b, X i b ∂fairCoin) = 0 := by
    rw [fairCoin, integral_bernoulliMeasure]
    simp [X, sign, smul_eq_mul]
    ring
  apply hoeffding_centered_rows (fun _ ↦ fairCoin) X (fun _ ↦ Measurable.of_discrete) _ hc ht
  intro i b
  rcases abs_le.mp (hd i) with ⟨hl,hr⟩
  cases b <;> simp [X, sign, hl, hr]
  linarith

/-- Lower tail for the number of successful independent rows, allowing the
events and the laws to differ. Means are computed from the actual events. -/
theorem independent_pass_lower_tail (μ : Fin m → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Fin m → Set E) (hA : ∀ i, MeasurableSet (A i)) {a t : ℝ}
    (ha : ∀ i, a ≤ (μ i).real (A i)) (ht : 0 ≤ t) :
    (Measure.pi μ).real {u | (∑ i, (A i).indicator (fun _ ↦ (1:ℝ)) (u i)) < a*m-t}
      ≤ Real.exp (-t^2/(2*m)) := by
  classical
  let X (i : Fin m) (x : E) := (μ i).real (A i) - (A i).indicator (fun _ ↦ (1:ℝ)) x
  have hx (i) : Measurable (X i) := measurable_const.sub (measurable_const.indicator (hA i))
  have hc (i) : (∫ x, X i x ∂μ i) = 0 := by
    dsimp only [X]
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator (hA i)),
      integral_indicator_const _ (hA i)]
    simp
  have hb (i) (x) : X i x ∈ Icc (-1) 1 := by
    have h0 : 0 ≤ (μ i).real (A i) := measureReal_nonneg
    have h1 : (μ i).real (A i) ≤ 1 := measureReal_le_one
    by_cases h : x ∈ A i <;> simp [X, h, Set.mem_Icc] <;> linarith
  apply le_trans _ (hoeffding_centered_rows μ X hx hb hc ht)
  refine measureReal_mono ?_
  intro u hu
  change t ≤ ∑ i, ((μ i).real (A i) - (A i).indicator (fun _ ↦ (1:ℝ)) (u i))
  rw [Finset.sum_sub_distrib]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ha i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  change _ < a*m-t at hu
  linarith

end LastIterate.Signs
