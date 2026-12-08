module

public import LastIterate.Signs.Suffix
public import LastIterate.FreshSample

/-! # Conditioning on independently sampled observation dates -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

/-- A countable independent parameter selecting a measurable sample-event.
Its conditional error probability is its selected fiber probability. -/
theorem independent_section_event {Ω J E : Type*} [MeasurableSpace Ω]
    [mJ : MeasurableSpace J] [MeasurableSpace E] [Countable J] [MeasurableSingletonClass J]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [IsProbabilityMeasure ν]
    {K : Ω → J} {Z : Ω → E} (hK : Measurable K) (hZ : HasLaw Z ν P) (hI : IndepFun K Z P)
    (A : J → Set E) (hA : ∀ k, MeasurableSet (A k)) :
    ∃ B : Set Ω, MeasurableSet B ∧ {ω | Z ω ∈ A (K ω)} ⊆ B ∧
      P[B.indicator (fun _ ↦ (1:ℝ)) | mJ.comap K] =ᵐ[P] fun ω ↦ ν.real (A (K ω)) := by
  classical
  let D := {z : J × E | z.2 ∈ A z.1}
  have hD : MeasurableSet D := by
    have he : D = ⋃ j : J, ({j} : Set J) ×ˢ A j := by ext z; simp [D]
    rw [he]
    exact MeasurableSet.iUnion (fun j ↦ (measurableSet_singleton j).prod (hA j))
  let F := D.indicator (fun _ ↦ (1:ℝ))
  let Z' := hZ.aemeasurable.mk Z
  have hmZ : Measurable Z' := hZ.aemeasurable.measurable_mk
  have heZ : Z =ᵐ[P] Z' := hZ.aemeasurable.ae_eq_mk
  have hmap : P.map Z' = ν := (Measure.map_congr heZ).symm.trans hZ.map_eq
  have hI' : IndepFun K Z' P := hI.congr .rfl heZ
  let T := {ω | Z ω ∈ A (K ω)}
  have hT : NullMeasurableSet T P := (hK.aemeasurable.prodMk hZ.aemeasurable).nullMeasurable hD
  obtain ⟨B,hsub,hB,hBT⟩ := hT.exists_measurable_superset_ae_eq
  have he : B.indicator (fun _ ↦ (1:ℝ)) =ᵐ[P] fun ω ↦ F (K ω,Z' ω) := by
    filter_upwards [hBT,heZ] with ω he hz
    have hiff : ω ∈ B ↔ (K ω,Z' ω) ∈ D := by change _ ↔ Z' ω ∈ A (K ω); rw [← hz]; exact he
    simp only [F,Set.indicator_apply,hiff]
  have hInt : Integrable (fun ω ↦ F (K ω,Z' ω)) P :=
    ((integrable_const 1).indicator hB).congr he
  have h := LastIterate.condExp_independent_pair hK hmZ hI' (measurable_const.indicator hD) hInt
  refine ⟨B,hB,hsub,(condExp_congr_ae he).trans (h.trans ?_)⟩
  rw [hmap]
  filter_upwards with ω
  calc
    _ = ∫ z, (A (K ω)).indicator (fun _ ↦ (1:ℝ)) z ∂ν := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [D,Set.indicator_apply,Set.mem_ofPred_eq]
    _ = _ := by rw [integral_indicator_const _ (hA _)]; simp

private def extendSupply {q N : ℕ} (i : ℕ) (x : Fin N → RowVector q) : RowVector q :=
  if h : i<N then x ⟨i,h⟩ else 0

/-- Conditional finite-supply version of the sign theorem, on the original
sample space. The conditional expectation of the failure indicator given
the dates is <=exp(-cr) a.s. Dates need only obey the schedule a.s. -/
theorem FiniteSignBound.independent_dates {c C α : ℝ} {Q : ℕ} (h : FiniteSignBound.{0} c C α Q)
    {q r N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (RowVector q)} [IsProbabilityMeasure μ] {X : ℕ → Ω → RowVector q}
    (hI : iIndepFun (fun a : Fin N ↦ X a.val) P) (hl : ∀ a : Fin N, HasLaw (X a.val) μ P)
    (hi : Integrable id μ) (hm : (∫ x, x ∂μ)=0) {t : ℝ} (ht : 1 ≤ t)
    (K : Ω → Fin r → ℕ) (hK : Measurable K)
    (hind : IndepFun K (fun ω (j : Fin N) ↦ X j.val ω) P)
    (hvalid : ∀ᵐ ω ∂P, GeometricSchedule Q t (K ω) ∧ ∀ i, K ω i ≤ N) (hr : C*((q:ℝ)+1) ≤ r) :
    ∃ B : Set Ω, MeasurableSet B ∧
      (∀ᵐ ω ∂P, P[B.indicator (fun _ ↦ (1:ℝ)) | MeasurableSpace.comap K inferInstance] ω ≤ Real.exp (-c*r)) ∧
      ∀ ω ∉ B, ∀ v, projectionEssSup μ v < ⊤ →
        α*r ≤ (signDateCount (fun i ↦ prefixValue X (K ω i) ω) v (projectionEssSup μ v):ℝ) := by
  classical
  let Z (ω : Ω) (j : Fin N) := X j.val ω
  let ν := Measure.pi (fun _ : Fin N ↦ μ)
  have hZ : HasLaw Z ν P := hI.hasLaw_pi hl
  have he (i : Fin N) : @extendSupply q N i.val = Function.eval i := by
    funext x; simp [extendSupply,i.isLt,Function.eval]
  have hL (i : Fin N) : HasLaw (@extendSupply q N i.val) μ ν := by
    rw [he]
    exact (measurePreserving_eval (fun _ : Fin N ↦ μ) i).hasLaw
  have hi' : iIndepFun (fun i : Fin N ↦ @extendSupply q N i.val) ν := by
    simp_rw [he]
    exact iIndepFun_pi (X := fun _ ↦ id) (μ := fun _ : Fin N ↦ μ) (fun _ ↦ aemeasurable_id)
  let eligible (k : Fin r → ℕ) := GeometricSchedule Q t k ∧ ∀ i, k i ≤ N
  have hex (k : Fin r → ℕ) : ∃ A : Set (Fin N → RowVector q), MeasurableSet A ∧
      ν.real A ≤ Real.exp (-c*r) ∧ (eligible k → ∀ z ∉ A, ∀ v, projectionEssSup μ v < ⊤ →
        α*r ≤ (signDateCount (fun i ↦ prefixValue extendSupply (k i) z) v (projectionEssSup μ v):ℝ)) := by
    by_cases hk : eligible k
    · obtain ⟨A,hmA,hp,hgood⟩ := h hi' hL hi hm ht k hk.1 hk.2 hr
      exact ⟨A,hmA,hp,fun _ ↦ hgood⟩
    · exact ⟨∅,MeasurableSet.empty,by rw [measureReal_empty]; positivity,fun h ↦ (hk h).elim⟩
  choose A hAm hAp hgood using hex
  obtain ⟨B,hBm,hsub,hcond⟩ := independent_section_event hK hZ hind A hAm
  obtain ⟨D,hDs,hmD,hpD⟩ := exists_measurable_superset_of_null (ae_iff.mp hvalid)
  refine ⟨D ∪ B,hmD.union hBm,?_,?_⟩
  · have heq : (D ∪ B).indicator (fun _ ↦ (1:ℝ)) =ᵐ[P] B.indicator (fun _ ↦ (1:ℝ)) := by
      filter_upwards [show ∀ᵐ ω ∂P, ω ∉ D by rw [ae_iff]; simpa using hpD] with ω hw
      simp [Set.indicator_apply,hw]
    filter_upwards [(condExp_congr_ae (m := MeasurableSpace.comap K inferInstance) heq).trans hcond] with ω hω
    exact hω.le.trans (hAp _)
  · intro ω hw v hv
    have hel : eligible (K ω) := by
      by_contra hbad
      exact hw (Or.inl (hDs hbad))
    have hnot : Z ω ∉ A (K ω) := fun hbad ↦ hw (Or.inr (hsub hbad))
    have hg := hgood (K ω) hel (Z ω) hnot v hv
    have hsum (i : Fin r) : prefixValue extendSupply (K ω i) (Z ω) = prefixValue X (K ω i) ω := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j<N := (Finset.mem_range.mp hj).trans_le (hel.2 i)
      simp [extendSupply,hjN,Z]
    simpa only [hsum] using hg

/-- Sequence version of the conditional assertion, with no truncation or
bounded-date hypothesis beyond the stated geometric schedule. The finite
number of windows has a deterministic upper bound on all possible dates. -/
theorem FiniteSignBound.independent_dates_sequence {c C α : ℝ} {Q : ℕ} (h : FiniteSignBound.{0} c C α Q)
    (hQ : 1 ≤ Q) {q r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (RowVector q)} [IsProbabilityMeasure μ] {X : ℕ → Ω → RowVector q}
    (hI : iIndepFun X P) (hl : ∀ i, HasLaw (X i) μ P)
    (hi : Integrable id μ) (hm : (∫ x, x ∂μ)=0) {t : ℝ} (ht : 1 ≤ t)
    (K : Ω → Fin r → ℕ) (hK : Measurable K)
    (hind : IndepFun K (fun ω i ↦ X i ω) P)
    (hvalid : ∀ᵐ ω ∂P, GeometricSchedule Q t (K ω)) (hr : C*((q:ℝ)+1) ≤ r) :
    ∃ B : Set Ω, MeasurableSet B ∧
      (∀ᵐ ω ∂P, P[B.indicator (fun _ ↦ (1:ℝ)) | MeasurableSpace.comap K inferInstance] ω ≤ Real.exp (-c*r)) ∧
      ∀ ω ∉ B, ∀ v, projectionEssSup μ v < ⊤ →
        α*r ≤ (signDateCount (fun i ↦ prefixValue X (K ω i) ω) v (projectionEssSup μ v):ℝ) := by
  let N := ⌈2*t*(Q:ℝ)^r⌉₊
  have hN : 2*t*(Q:ℝ)^r ≤ (N:ℝ) := Nat.le_ceil _
  let g (a : ℕ → RowVector q) (j : Fin N) := a j.val
  have hg : Measurable g := Measurable.of_eval (fun j ↦ measurable_pi_apply j.val)
  have hKI : IndepFun K (fun ω (j : Fin N) ↦ X j.val ω) P := hind.comp measurable_id hg
  apply h.independent_dates (hI.precomp (@Fin.val_injective N)) (fun i ↦ hl i.val) hi hm ht K hK hKI _ hr
  filter_upwards [hvalid] with ω hω
  refine ⟨hω,fun i ↦ ?_⟩
  have hpow : (Q:ℝ)^i.val ≤ (Q:ℝ)^r := pow_le_pow_right₀ (by exact_mod_cast hQ) i.isLt.le
  exact_mod_cast ((hω i).2.le.trans ((mul_le_mul_of_nonneg_left hpow (by linarith only [ht] : 0 ≤ 2*t)).trans hN))

end LastIterate.Signs
