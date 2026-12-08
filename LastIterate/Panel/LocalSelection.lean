module

public import LastIterate.Panel.LocalExceptions
public import LastIterate.Cross.LagBank

/-! # Fixing independent selected lag values without charging every possible value -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ}

/-- Exactly one failure budget per sampled coordinate. The witness for
each possible value may differ, but no union bound over these values is
taken. The conclusion concerns the actual lag draw. -/
theorem choose_lag_exceptions (h₀ : m₀≤m) (hm : m≤mΩ) (T : Fin r → Finset ℕ)
    {K : Ω → Fin r → ℕ} (hK : Measurable K) (hind : Indep m (MeasurableSpace.comap K inferInstance) P)
    (good : ℕ → Ω → Prop) {b : ℝ} (hb : 0≤b)
    (h : ∀ i, ∀ j∈T i, ∃ D : Set Ω, MeasurableSet[m] D ∧ CondSmall P m₀ D b ∧ ∀ ω∉D,good j ω) :
    ∃ B : Set Ω, MeasurableSet[m ⊔ MeasurableSpace.comap K inferInstance] B ∧
      CondSmall P m₀ B (r*b) ∧ ∀ ω∉B, ∀ i,K ω i∈T i → good (K ω i) ω := by
  classical
  let bank := MeasurableSpace.comap K inferInstance
  have hk (i : Fin r) : Measurable[bank] (fun ω ↦ K ω i) := (measurable_pi_apply i).comp (Measurable.of_comap_le le_rfl)
  let L := m⊔bank
  let : MeasurableSpace Ω := mΩ
  have hL : L≤mΩ := sup_le hm hK.comap_le
  let D (i:Fin r) (j:ℕ) := if hj : j∈T i then (h i j hj).choose else ∅
  have hD (i j) (hj:j∈T i) : MeasurableSet[m] (D i j) ∧ CondSmall P m₀ (D i j) b ∧ ∀ ω∉D i j,good j ω := by
    simpa only [D,dite_eq_left hj] using (h i j hj).choose_spec
  let F (i : Fin r) := ⋃ j∈T i,D i j ∩ (fun ω ↦ K ω i) ⁻¹' {j}
  have hF (i) : MeasurableSet[L] (F i) := (T i).measurableSet_biUnion (fun j hj ↦
    (show MeasurableSet[L] (D i j) from (show m≤L from le_sup_left) _ (hD i j hj).1).inter
      (((hk i).mono (show bank≤L from le_sup_right) le_rfl) (measurableSet_singleton _)))
  have hFc (i) : CondSmall P m₀ (F i) b := condSmall_independent_choice h₀ hm (T i) (D i)
    (fun j hj ↦ (hD i j hj).1) hb (fun j hj ↦ (hD i j hj).2.1) ((measurable_pi_apply i).comp hK)
    (indep_of_indep_of_le hind le_rfl (hk i).comap_le)
  let B := ⋃ i∈(Finset.univ : Finset (Fin r)),F i
  refine ⟨B,Finset.univ.measurableSet_biUnion (fun i _ ↦ hF i),?_,?_⟩
  · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      CondSmall.finUnion Finset.univ F (fun _ ↦ b) (fun i _ ↦ hL _ (hF i)) (fun i _ ↦ hFc i)
  · intro ω hω i hi
    apply (hD i (K ω i) hi).2.2 ω
    intro hh
    exact hω (by simp only [B,F,Set.mem_iUnion,Finset.mem_univ,exists_prop,Set.mem_inter_iff,Set.mem_preimage,
      Set.mem_singleton_iff]; exact ⟨i,trivial,K ω i,hi,hh,rfl⟩)

omit [IsProbabilityMeasure P] in
/-- The uniform product law itself supplies admissibility simultaneously
for every sampled index, even when the input functions are invalid on an
ambient null set. -/
theorem uniform_lags_ae {Q t : ℕ} (hQ : 0<Q) (ht : 0<t) {K : Ω → Fin r → ℕ}
    (hK : Measurable K) (hL : P.map K = Cross.rowLaw Q r t) :
    ∀ᵐ ω ∂P, ∀ b:Fin r,K ω b∈Finset.Ico (t*Q^b.val) (2*(t*Q^b.val)) := by
  let T (i:Fin r) := t*Q^i.val
  let ν (i:Fin r) := Cross.lagLaw (T i)
  let (i : Fin r) : IsProbabilityMeasure (ν i) := Cross.lagLaw_probability (Nat.mul_pos ht (pow_pos hQ _))
  apply ae_all_iff.mpr
  intro i
  have hm : MeasurePreserving K P (Measure.pi ν) := ⟨hK,hL⟩
  have he := (measurePreserving_eval ν i).comp hm
  have ha : ∀ᵐ j ∂ν i, j∈Finset.Ico (T i) (2*T i) := by
    rw [ae_iff]
    exact (uniformOn_eq_zero_iff (Finset.finite_toSet _)).mpr (by ext j; simp)
  exact he.quasiMeasurePreserving.ae ha

end LastIterate.Panel
