module

public import LastIterate.Signs.RowGhost

/-! # Removing the auxiliary reference rows -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

variable {q M m : ℕ}

/-- Number of rows scoring at least γ times their own mean absolute score. -/
@[expose] noncomputable def originalCount (γ : ℝ) (μ : Fin m → Measure (RowVector q))
    (x : Fin m → RowVector q) (v : RowVector q) : ℝ := by
  classical
  exact ∑ i, if γ*projectionMass (μ i) id v ≤ ⟪v,x i⟫ then 1 else 0

theorem measurable_originalCount (γ : ℝ) (μ : Fin m → Measure (RowVector q)) (v : RowVector q) :
    Measurable (fun x ↦ originalCount γ μ x v) := by
  classical
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_le measurable_const
    ((innerSL ℝ v).continuous.measurable.comp (measurable_pi_apply i))) measurable_const measurable_const

private theorem at_most_few_failures {E : Type*} [MeasurableSpace E]
    (ν : Fin m → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (A : Fin m → Set E)
    (hA : ∀ i, MeasurableSet (A i)) {p : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hprob : ∀ i, (ν i).real (A i) ≤ p/32) :
    3/4 ≤ (Measure.pi ν).real {y | (∑ i, (A i).indicator (fun _ ↦ (1:ℝ)) (y i)) ≤ p*m/8} := by
  let P := Measure.pi ν
  let f (i : Fin m) (y : Fin m → E) := (A i).indicator (fun _ ↦ (1:ℝ)) (y i)
  have hI (i) : Integrable (f i) P := (measurePreserving_eval ν i).integrable_comp_of_integrable
    ((integrable_const _).indicator (hA i))
  have hf (i) : (∫ y, f i y ∂P) = (ν i).real (A i) := by
    let e := measurePreserving_eval ν i
    have h := integral_map e.aemeasurable (measurable_const.indicator (hA i)).aestronglyMeasurable
      (f := (A i).indicator (fun _ ↦ (1:ℝ)))
    rw [e.map_eq, integral_indicator_const _ (hA i)] at h
    simpa [smul_eq_mul] using h.symm
  have hmean : (∫ y, ∑ i, f i y ∂P) ≤ p*m/32 := by
    rw [integral_finsetSum _ (fun i _ ↦ hI i)]
    simp_rw [hf]
    calc
      _ ≤ ∑ _i : Fin m, p/32 := Finset.sum_le_sum (fun i _ ↦ hprob i)
      _ = _ := by simp; ring
  let D := {y : Fin m → E | p*m/8 < ∑ i, f i y}
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ (fun i _ ↦ (measurable_const.indicator (hA i)).comp (measurable_pi_apply i)))
  have ht : 0 < p*m/8 := by positivity
  have hmark := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
    (fun y ↦ Finset.sum_nonneg (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (y i))))
    (integrable_finsetSum Finset.univ (fun i _ ↦ hI i)) (p*m/8)
  have hle : P.real D ≤ 1/4 := by
    apply (measureReal_mono (s₁ := D) (s₂ := {y | p*m/8 ≤ ∑ i, f i y}) (fun y hy ↦
      (show p*m/8 < ∑ i, f i y from hy).le)
      (measure_ne_top P _)).trans
    apply (mul_le_mul_iff_right₀ ht).mp
    exact (hmark.trans hmean).trans_eq (by ring)
  rw [show {y | (∑ i, (A i).indicator (fun _ ↦ (1:ℝ)) (y i)) ≤ p*m/8} = Dᶜ by ext; simp [D, f],
    measureReal_compl hD, probReal_univ]
  linarith

variable [NeZero M]

/-- Source reduction from augmented rows back to original rows in any fixed
countable direction set. The original witness is chosen before taking its
reference sections; only that witness's low reference rows need be counted. -/
theorem original_rows_countable_bound {κ : Type*} [Countable κ]
    (μ : Fin m → Measure (RowVector q)) [∀ i, IsProbabilityMeasure (μ i)] (v : κ → RowVector q)
    (hi : ∀ i, Integrable id (μ i)) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ) (hm : 0 < m)
    (hcopy : (1-p)^M ≤ p/32) (hpos : ∀ i k, 0 < projectionMass (μ i) id (v k))
    (hsuccess : ∀ i k, p ≤ (μ i).real {x | γ*projectionMass (μ i) id (v k) ≤ ⟪v k,x⟫})
    (hlarge : Real.exp (-(3*p*m/16)^2/(2*m)) ≤ 1/2) :
    let θ := γ/(16*M/p)
    (Measure.pi μ).real {x | ∃ k, originalCount (θ*γ) μ x (v k) < p*m/4}
      ≤ (8/3) * (faceCapacity (4*M*m) q * Real.exp (-(p*m/4)^2/(2*m))) := by
  classical
  let θ := γ/(16*M/p)
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let ν (i : Fin m) := referenceLaw (μ i) M
  let Q (i : Fin m) := (μ i).prod (ν i)
  let A := {x : Fin m → RowVector q | ∃ k, originalCount (θ*γ) μ x (v k) < p*m/4}
  let S := {z : Fin m → AugmentedRow q M | ∃ k, passCount θ z (v k) < p*m/2}
  have hA : MeasurableSet A := by
    dsimp [A]
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun _ ↦ measurableSet_lt (measurable_originalCount ..) measurable_const)
  have hS : MeasurableSet S := by
    dsimp [S]
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun _ ↦ measurableSet_lt (measurable_passCount ..) measurable_const)
  let e := MeasurableEquiv.arrowProdEquivProdArrow (RowVector q) (Fin M → RowVector q) (Fin m)
  have he := (measurePreserving_arrowProdEquivProdArrow _ _ _ μ ν).symm
  have hw := witness_probability_le (Measure.pi μ) (Measure.pi ν) hA (hS.preimage e.symm.measurable)
    (c := (3:ℝ)/4) (fun x hx ↦ by
      obtain ⟨k,hk⟩ := hx
      let D (i : Fin m) := {y : Fin M → RowVector q |
        referenceMax (fun a ↦ ⟪v k,a⟫) y < γ*projectionMass (μ i) id (v k)}
      have hD (i) : MeasurableSet (D i) := measurableSet_lt
        (measurable_referenceMax (innerSL ℝ (v k)).continuous.measurable) measurable_const
      have hbad (i) : (ν i).real (D i) ≤ p/32 :=
        (referenceMax_lower_tail (innerSL ℝ (v k)).continuous.measurable (hsuccess i k)).trans hcopy
      apply (at_most_few_failures ν D hD hp hm hbad).trans (measureReal_mono ?_ (measure_ne_top _ _))
      intro y hy
      refine ⟨k,?_⟩
      change passCount θ (fun i ↦ (x i, y i)) (v k) < p*m/2
      have hcomp : passCount θ (fun i ↦ (x i, y i)) (v k) ≤
          originalCount (θ*γ) μ x (v k) + ∑ i, (D i).indicator (fun _ ↦ (1:ℝ)) (y i) := by
        unfold passCount originalCount
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have hn := Set.indicator_nonneg (s := D i) (fun _ _ ↦ (zero_le_one : (0:ℝ) ≤ 1)) (y i)
        by_cases hweak : y i ∈ D i
        · rw [Set.indicator_of_mem hweak]
          split_ifs <;> norm_num
        · rw [Set.indicator_of_notMem hweak, add_zero]
          by_cases hpass : rowPasses θ (x i,y i) (v k)
          · have hgood : γ*projectionMass (μ i) id (v k) ≤ referenceMax (fun a ↦ ⟪v k,a⟫) (y i) :=
              le_of_not_gt hweak
            have hO := (mul_le_mul_of_nonneg_left hgood hθ.le).trans hpass
            rw [← mul_assoc] at hO
            simp [hpass, hO]
          · simp [hpass]
            positivity
      change (∑ i, (D i).indicator (fun _ ↦ (1:ℝ)) (y i)) ≤ p*m/8 at hy
      linarith only [hcomp, hk, hy, mul_nonneg hp.le (Nat.cast_nonneg m)])
  change 3/4 * (Measure.pi μ).real A ≤ ((Measure.pi μ).prod (Measure.pi ν)).real (e.symm ⁻¹' S) at hw
  rw [he.measureReal_preimage hS.nullMeasurableSet] at hw
  have hpass (i : Fin m) (k : κ) : 15*p/16 ≤ (Q i).real {y | rowPasses θ y (v k)} :=
    augmented_row_pass_probability (innerSL ℝ (v k)).continuous.measurable
      ((innerSL ℝ (v k)).integrable_comp (hi i)) hp hγ.le (hpos i k) (hsuccess i k)
  have hg := augmented_ghost_bound Q hθ.le hp.le v hpass hlarge
  change (Measure.pi Q).real S ≤ _ at hg
  change (Measure.pi μ).real A ≤ _
  linarith only [hw, hg]

end LastIterate.Signs
