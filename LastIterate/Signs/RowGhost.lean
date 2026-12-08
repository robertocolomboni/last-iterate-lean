module

public import LastIterate.Signs.RowSwap

/-! # From two-sample discrepancy to the uniform augmented test count -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-- If each failing first sample has many witnesses in the second sample,
the joint event has at least the corresponding product probability. This
section argument avoids needing a separately measurable witness selector. -/
theorem witness_probability_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure E) (Q : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set E} (hA : MeasurableSet A) {S : Set (E × F)} (hS : MeasurableSet S)
    {c : ℝ} (hw : ∀ x ∈ A, c ≤ Q.real {y | (x,y) ∈ S}) :
    c * P.real A ≤ (P.prod Q).real S := by
  rw [probability_prod_sections _ _ hS]
  let f (x : E) := Q.real {y | (x,y) ∈ S}
  have hm : Measurable f := (measurable_measure_prodMk_left hS).ennreal_toReal
  have hi : Integrable f P := Integrable.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x ↦ by
      rw [Real.norm_of_nonneg (show 0 ≤ f x from measureReal_nonneg)]
      exact measureReal_le_one))
  have h := integral_mono ((integrable_const c).indicator hA) hi (fun x ↦ by
    by_cases hx : x ∈ A
    · simpa only [Set.indicator_of_mem hx] using hw x hx
    · simpa only [Set.indicator_of_notMem hx] using (measureReal_nonneg : 0 ≤ f x))
  simpa only [integral_indicator_const _ hA, smul_eq_mul, mul_comm c] using h

variable {q M m : ℕ} [NeZero M]

private lemma passCount_indicator (θ : ℝ) (x : Fin m → AugmentedRow q M) (v : RowVector q) :
    passCount θ x v = ∑ i, {y | rowPasses θ y v}.indicator (fun _ ↦ (1:ℝ)) (x i) := by
  classical
  simp only [passCount, Set.indicator_apply, Set.mem_ofPred_eq]

/-- Ghost-sample claim in the source. A first-sample failure in some
direction is detected in the independent copy with probability >=1/2;
that copy uses the matching, possibly nonidentical law for each row. -/
theorem augmented_ghost_bound {κ : Type*} [Countable κ]
    (μ : Fin m → Measure (AugmentedRow q M)) [∀ i, IsProbabilityMeasure (μ i)]
    {θ p : ℝ} (hθ : 0 ≤ θ) (hp : 0 ≤ p) (v : κ → RowVector q)
    (hpass : ∀ i k, 15*p/16 ≤ (μ i).real {y | rowPasses θ y (v k)})
    (hlarge : Real.exp (-(3*p*m/16)^2/(2*m)) ≤ 1/2) :
    (Measure.pi μ).real {x | ∃ k, passCount θ x (v k) < p*m/2}
      ≤ 2 * (faceCapacity (4*M*m) q * Real.exp (-(p*m/4)^2/(2*m))) := by
  let P := Measure.pi μ
  let A := {x : Fin m → AugmentedRow q M | ∃ k, passCount θ x (v k) < p*m/2}
  let S := {z : (Fin m → AugmentedRow q M) × (Fin m → AugmentedRow q M) |
    ∃ k, p*m/4 ≤ passCount θ z.1 (v k) - passCount θ z.2 (v k)}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ k, {x | passCount θ x (v k) < p*m/2} from Set.ofPred_exists ..]
    exact MeasurableSet.iUnion (fun k ↦ measurableSet_lt (measurable_passCount ..) measurable_const)
  have hS : MeasurableSet S := by
    dsimp [S]
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun k ↦ measurableSet_le measurable_const
      (((measurable_passCount θ (v k)).comp measurable_fst).sub ((measurable_passCount θ (v k)).comp measurable_snd)))
  have hbig (k : κ) : 1/2 ≤ P.real {x | 3*p*m/4 ≤ passCount θ x (v k)} := by
    let B := {x : Fin m → AugmentedRow q M | passCount θ x (v k) < 3*p*m/4}
    have hB : MeasurableSet B := measurableSet_lt (measurable_passCount ..) measurable_const
    have hb := independent_pass_lower_tail μ (fun _ ↦ {y | rowPasses θ y (v k)})
      (fun _ ↦ measurableSet_rowPasses ..) (a := 15*p/16) (t := 3*p*m/16)
      (fun i ↦ hpass i k) (by positivity)
    simp_rw [← passCount_indicator, show (15*p/16)*m-3*p*m/16=3*p*m/4 by ring] at hb
    have hle : P.real B ≤ 1/2 := hb.trans hlarge
    rw [show {x | 3*p*m/4 ≤ passCount θ x (v k)} = Bᶜ by ext; simp [B], measureReal_compl hB, probReal_univ]
    linarith
  have hw := witness_probability_le P P hA (hS.preimage measurable_swap) (c := (1:ℝ)/2)
    (fun x hx ↦ by
      obtain ⟨k,hk⟩ := hx
      apply (hbig k).trans (measureReal_mono ?_ (measure_ne_top _ _))
      intro y hy
      refine ⟨k,?_⟩
      change 3*p*m/4 ≤ passCount θ y (v k) at hy
      change p*m/4 ≤ passCount θ y (v k) - passCount θ x (v k)
      linarith)
  rw [Measure.measurePreserving_swap.measureReal_preimage hS.nullMeasurableSet] at hw
  have hd := paired_discrepancy_tail μ hθ v (t := p*m/4) (by positivity)
  change (P.prod P).real S ≤ _ at hd
  change P.real A ≤ _
  linarith only [hw, hd]

end LastIterate.Signs
