module

public import LastIterate.Signs.RowConcentration

/-! # Randomly exchanging the paired augmented rows -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

variable {q M m : ℕ} [NeZero M]

/-- Number of passing rows, cast to real so thresholds need no rounding. -/
@[expose] noncomputable def passCount (θ : ℝ) (y : Fin m → AugmentedRow q M) (v : RowVector q) : ℝ := by
  classical
  exact ∑ i, if rowPasses θ (y i) v then 1 else 0

theorem measurable_passCount (θ : ℝ) (v : RowVector q) :
    Measurable (fun y : Fin m → AugmentedRow q M ↦ passCount θ y v) := by
  classical
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite ((measurableSet_rowPasses θ v).preimage (measurable_pi_apply i))
    measurable_const measurable_const

@[expose] def exchange {E : Type*} (b : Bool) (x : E × E) : E × E := if b then x else x.swap

/-- Coordinatewise swapping leaves the paired sample invariant, even when
each row has its own distribution. -/
theorem paired_exchange_preserves {E : Type*} [MeasurableSpace E] (μ : Fin m → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (σ : Fin m → Bool) :
    MeasurePreserving (fun z : Fin m → E × E ↦ fun i ↦ exchange (σ i) (z i))
      (Measure.pi (fun i ↦ (μ i).prod (μ i))) (Measure.pi (fun i ↦ (μ i).prod (μ i))) := by
  apply measurePreserving_pi
  intro i
  cases σ i
  · exact Measure.measurePreserving_swap
  · exact MeasurePreserving.id _

private def bit (b : Bool) : ℝ := if b then 1 else 0

private def jump (b : Bool × Fin m → Bool) (i : Fin m) : ℝ :=
  bit (b (true,i)) - bit (b (false,i))

private lemma jump_abs (b : Bool × Fin m → Bool) (i : Fin m) : |jump b i| ≤ 1 := by
  cases h : b (true,i) <;> cases h' : b (false,i) <;> norm_num [jump, bit, h, h']

/-- Conditional on the two arrays, the event of an exchange discrepancy
in ANY direction is contained in the finite union of Hoeffding events for
the realizable patterns. No measurability of a direction selector is used. -/
theorem swapped_discrepancy_tail {θ : ℝ} (hθ : 0 ≤ θ)
    (z : Fin m → AugmentedRow q M × AugmentedRow q M) {t : ℝ} (ht : 0 ≤ t) :
    (coinCube m).real {σ | ∃ v, t ≤ passCount θ (fun i ↦ (exchange (σ i) (z i)).1) v -
        passCount θ (fun i ↦ (exchange (σ i) (z i)).2) v}
      ≤ faceCapacity (4*M*m) q * Real.exp (-t^2/(2*m)) := by
  classical
  let y (j : Bool × Fin m) := if j.1 then (z j.2).1 else (z j.2).2
  let B := pairedPassPatterns θ y
  let A (b : Bool × Fin m → Bool) := {σ | t ≤ signedSum (jump b) σ}
  have hsub : {σ : Fin m → Bool | ∃ v, t ≤ passCount θ (fun i ↦ (exchange (σ i) (z i)).1) v -
        passCount θ (fun i ↦ (exchange (σ i) (z i)).2) v} ⊆ ⋃ b ∈ B, A b := by
    rintro σ ⟨v,hv⟩
    let b (j : Bool × Fin m) := decide (rowPasses θ (y j) v)
    have hb : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      v, fun _ ↦ decide_eq_true_iff⟩
    refine Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨hb,?_⟩⟩
    refine hv.trans_eq ?_
    unfold passCount signedSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : σ i <;> simp [exchange, h, sign, jump, bit, b, y]
  apply (measureReal_mono hsub (measure_ne_top (coinCube m) _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _b ∈ B, Real.exp (-t^2/(2*m)) := Finset.sum_le_sum
      (fun b _ ↦ signed_exchange_tail _ (jump_abs b) ht)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast pairedPassPatterns_card_le hθ y

/-- Real-valued Fubini for an event on a product of probability spaces. -/
theorem probability_prod_sections {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure E) (Q : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set (E × F)} (hS : MeasurableSet S) :
    (P.prod Q).real S = ∫ x, Q.real {y | (x,y) ∈ S} ∂P := by
  rw [← integral_indicator_one hS]
  change (∫ z, S.indicator (fun _ ↦ (1:ℝ)) z ∂(P.prod Q)) = _
  rw [integral_prod _ ((integrable_const (1:ℝ)).indicator hS)]
  apply integral_congr_ae
  filter_upwards with x
  have hs := hS.preimage (measurable_const.prodMk measurable_id : Measurable (fun y : F ↦ (x,y)))
  change _ = Q.real ((fun y : F ↦ (x,y)) ⁻¹' S)
  rw [← integral_indicator_one hs]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : (x,y) ∈ S <;> simp [h]

/-- Integrate a randomized relabelling bound while retaining the original
law. The maps for individual coins preserve P, but need not preserve points. -/
theorem randomized_event_bound {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure E) (Q : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : F → E → E) (hf : Measurable (fun w : E × F ↦ f w.2 w.1))
    (hp : ∀ b, MeasurePreserving (f b) P P) {S : Set E} (hS : MeasurableSet S)
    {c : ℝ} (hbound : ∀ z, Q.real {b | f b z ∈ S} ≤ c) : P.real S ≤ c := by
  let A := {w : E × F | f w.2 w.1 ∈ S}
  have hA : MeasurableSet A := hS.preimage hf
  have hr : (Q.prod P).real (Prod.swap ⁻¹' A) = (P.prod Q).real A :=
    Measure.measurePreserving_swap.measureReal_preimage hA.nullMeasurableSet
  have hl : (Q.prod P).real (Prod.swap ⁻¹' A) = P.real S := by
    rw [probability_prod_sections _ _ (hA.preimage measurable_swap)]
    calc
      _ = ∫ _ : F, P.real S ∂Q := by
        apply integral_congr_ae
        filter_upwards with b
        exact (hp b).measureReal_preimage hS.nullMeasurableSet
      _ = _ := by simp
  rw [← hl, hr, probability_prod_sections _ _ hA]
  apply le_trans _ (show (∫ _ : E, c ∂P) ≤ c by simp)
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall (fun _ ↦ measureReal_nonneg)
  · exact integrable_const c
  · exact Filter.Eventually.of_forall hbound

/-- The discrepancy of two independent augmented samples in a countable class
of directions. Their rows may have distinct laws. -/
theorem paired_discrepancy_tail {κ : Type*} [Countable κ]
    (μ : Fin m → Measure (AugmentedRow q M)) [∀ i, IsProbabilityMeasure (μ i)]
    {θ : ℝ} (hθ : 0 ≤ θ) (v : κ → RowVector q) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi μ).prod (Measure.pi μ)).real
      {z | ∃ k, t ≤ passCount θ z.1 (v k) - passCount θ z.2 (v k)}
      ≤ faceCapacity (4*M*m) q * Real.exp (-t^2/(2*m)) := by
  let A := {z : (Fin m → AugmentedRow q M) × (Fin m → AugmentedRow q M) |
    ∃ k, t ≤ passCount θ z.1 (v k) - passCount θ z.2 (v k)}
  have hm : MeasurableSet A := by
    dsimp [A]
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_le measurable_const (((measurable_passCount θ (v k)).comp measurable_fst).sub
      ((measurable_passCount θ (v k)).comp measurable_snd))
  let P := Measure.pi (fun i ↦ (μ i).prod (μ i))
  have hp := measurePreserving_arrowProdEquivProdArrow _ _ _ μ μ
  rw [show _ = ((Measure.pi μ).prod (Measure.pi μ)).real A from rfl,
    ← hp.measureReal_preimage hm.nullMeasurableSet]
  apply randomized_event_bound P (coinCube m) (fun σ z i ↦ exchange (σ i) (z i)) _
    (paired_exchange_preserves μ) (hm.preimage hp.measurable)
  · intro z
    apply le_trans _ (swapped_discrepancy_tail hθ z ht)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro σ ⟨k,hk⟩
    exact ⟨v k,hk⟩
  · apply Measurable.of_eval
    intro i
    exact Measurable.ite ((measurableSet_singleton true).preimage
      ((measurable_pi_apply i).comp measurable_snd))
      ((measurable_pi_apply i).comp measurable_fst)
      (measurable_swap.comp ((measurable_pi_apply i).comp measurable_fst))

end LastIterate.Signs
