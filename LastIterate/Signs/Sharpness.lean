module

public import LastIterate.Signs.SharpBlocks
public import LastIterate.Signs.SharpProjection

/-! # Sharpness of the number of dates (immediately after `sign:theorem`) -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q r : ℕ} {X : ℕ → Ω → RowVector q}

/-- Unit witnesses strictly missing all dates, with the same extended-real
essential support used in the boxed upper bound. -/
@[expose] noncomputable def unitBallDateFailure (X : ℕ → Ω → RowVector q) (k : Fin r → ℕ) : Set Ω :=
  {ω | ∃ v : RowVector q, ‖v‖ = 1 ∧ ∀ i : Fin r,
    (⟪v,prefixValue X (k i) ω⟫ : EReal) < -projectionEssSup (uniformUnitBall q) v}

/-- Even with only a.e.-measurable observations, the event is completed-
measurable: in the finite tuple of sums it is the union, over all unit
directions, of open sets cut out by finitely many strict inequalities. -/
theorem nullMeasurableSet_unitBallDateFailure (hX : ∀ i, AEMeasurable (X i) P) (k : Fin r → ℕ) :
    NullMeasurableSet (unitBallDateFailure X k) P := by
  let A : Set (Fin r → RowVector q) := ⋃ v : {v : RowVector q // ‖v‖ = 1}, ⋂ i : Fin r,
    {s | ⟪v.val,s i⟫ < -1}
  have hA : IsOpen A := isOpen_iUnion (fun v ↦ isOpen_iInter_of_finite (fun i ↦ isOpen_lt
    ((innerSL ℝ v.val).continuous.comp (continuous_apply i)) continuous_const))
  let Y (ω : Ω) (i : Fin r) := prefixValue X (k i) ω
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.mpr (fun i ↦ Finset.aemeasurable_fun_sum _ (fun j _ ↦ hX j))
  have he : unitBallDateFailure X k = Y ⁻¹' A := by
    ext ω
    simp only [unitBallDateFailure,Set.mem_ofPred_eq,mem_preimage,A,mem_iUnion,mem_iInter,Y]
    constructor
    · rintro ⟨v,hv,h⟩
      refine ⟨⟨v,hv⟩,fun i ↦ ?_⟩
      exact EReal.coe_lt_coe_iff.mp ((h i).trans_eq (congrArg Neg.neg (uniformUnitBall_projectionEssSup hv)))
    · rintro ⟨v,h⟩
      refine ⟨v.val,v.property,fun i ↦ ?_⟩
      rw [uniformUnitBall_projectionEssSup v.property]
      exact EReal.coe_lt_coe_iff.mpr (h i)
  rw [he]
  exact hY.nullMeasurable hA.measurableSet

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.


 -/
theorem sign_dates_sharpness [IsProbabilityMeasure P] (hr : 1 ≤ r) (hrq : r ≤ q)
    {Q : ℕ} (hQ : 1 ≤ Q) (hI : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (uniformUnitBall q) P) :
    Tendsto (fun t : ℕ ↦ P.real (unitBallDateFailure X (fun i : Fin r ↦ t * Q ^ i.val))) atTop (𝓝 1) := by
  cases r with
  | zero => omega
  | succ d =>
    let e := EuclideanSpace.basisFun (Fin q) ℝ ⟨0,by omega⟩
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one _
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (uniformUnitBall_prefix_projection_escape hI hX he)
      tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
    intro t
    let k (i : ℕ) := t * Q ^ i
    have hk : Monotone k := fun i j hij ↦ Nat.mul_le_mul_left _ (pow_right_mono₀ hQ hij)
    have hk0 : k 0 = t := by simp [k]
    obtain ⟨U,hUm,hu,hUS,hproj⟩ := independent_future_orthogonal_unit (d := d) hI (fun i ↦ (hX i).aemeasurable) hrq k hk
    rw [hk0] at hUS hproj
    have ht := independent_unit_prefix_projection_tail hI hX t hUm hu hUS he
    change P.real {ω | 1 < |⟪e,prefixValue X t ω⟫|} ≤ P.real (unitBallDateFailure X _)
    rw [measureReal_def,← ht]
    refine measureReal_mono ?_
    intro ω hω
    change 1 < |⟪U ω,prefixValue X t ω⟫| at hω
    rcases lt_abs.mp hω with hp | hn
    · refine ⟨-(U ω),by simp [hu],fun i ↦ ?_⟩
      have hv : ‖-(U ω)‖ = 1 := by simp [hu]
      rw [uniformUnitBall_projectionEssSup hv,inner_neg_left]
      have hh := hproj ω i.val (Nat.le_of_lt_succ i.isLt)
      exact EReal.coe_lt_coe_iff.mpr (neg_lt_neg (hh.trans_gt hp))
    · refine ⟨U ω,hu ω,fun i ↦ ?_⟩
      rw [uniformUnitBall_projectionEssSup (hu ω)]
      have hh := hproj ω i.val (Nat.le_of_lt_succ i.isLt)
      exact EReal.coe_lt_coe_iff.mpr (hh.trans_lt (by linarith only [hn]))

end LastIterate.Signs
