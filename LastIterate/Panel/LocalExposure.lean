module

public import LastIterate.Panel.VectorTail
public import LastIterate.Panel.LocalHistory

/-! # Conditional vector exposure on the learner's own fresh block -/
public section
namespace LastIterate.Panel
open Set MeasureTheory ProbabilityTheory Real
open scoped BigOperators

variable {Ω Z E A : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Transfer a product section estimate to the pullback on an arbitrary
underlying measurable space. The exceptional set is specified jointly. -/
theorem condExp_joint_exception (hm : m ≤ mΩ)
    {S : Ω → Z} (hS : Measurable S) (hi : Indep m (mZ.comap S) P) (hL : P.map S = μ)
    {U : Ω → A} (hU : Measurable[m] U) {D : Set (A × Z)} (hD : MeasurableSet D)
    {b : ℝ} (h : ∀ ω, μ.real (Prod.mk (U ω) ⁻¹' D) ≤ b) :
    P[({ω | (U ω,S ω) ∈ D}).indicator (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P] fun _ ↦ b := by
  let B := {ω | (U ω,S ω) ∈ D}
  let F (p : Ω × Z) := D.indicator (fun _ ↦ (1:ℝ)) (U p.1,p.2)
  have hf : Measurable[m.prod mZ] F := (measurable_const.indicator hD).comp
    ((hU.comp measurable_fst).prodMk measurable_snd)
  have hmB : MeasurableSet B := ((hU.mono hm le_rfl).prodMk hS) hD
  have he : (fun ω ↦ F (ω,S ω)) = B.indicator (fun _ ↦ 1) := by
    funext ω; by_cases hx : (U ω,S ω)∈D <;> simp [B,F,hx]
  have hh := condExp_fresh_sample hm hS hi hL hf (he ▸ (integrable_const _).indicator hmB)
  rw [he] at hh
  refine hh.le.trans (.of_forall fun ω ↦ ?_)
  have hz : (fun z ↦ F (ω,z)) = (Prod.mk (U ω) ⁻¹' D).indicator (fun _ ↦ 1) := by
    funext z; by_cases hx : (U ω,z)∈D <;> simp [F,hx]
  change (∫z,F (ω,z) ∂μ) ≤ b
  rw [hz,integral_indicator_const _ (measurable_prodMk_left hD)]
  simpa using h ω

theorem condExp_vector_sum_tail (hm : m ≤ mΩ) {j : ℕ} (hj : 0<j)
    {Y : A → Z → E} (hY : Measurable (Function.uncurry Y))
    (hb : ∀ a z, ‖Y a z‖ ≤ 2) (hc : ∀ a, (∫z,Y a z ∂μ)=0) {U : Ω → A}
    (hU : Measurable[m] U) {S : Ω → Fin j → Z} (hS : Measurable S)
    (hi : Indep m (MeasurableSpace.comap S inferInstance) P)
    (hL : P.map S = Measure.pi (fun _ ↦ μ)) {u : ℝ} (hu : 2≤u) :
    P[({ω | 16*sqrt ((j:ℝ)*u) ≤ ‖∑ i,Y (U ω) (S ω i)‖}).indicator
      (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P] fun _ ↦ exp (-u) := by
  let D := {p : A × (Fin j → Z) | 16*sqrt ((j:ℝ)*u) ≤ ‖∑ i,Y p.1 (p.2 i)‖}
  have hD : MeasurableSet D := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ (fun i _ ↦ hY.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))).norm
  apply condExp_joint_exception (D := D) hm hS hi hL hU hD
  intro ω
  exact Exposure.vector_sum_tail μ (hY.comp measurable_prodMk_left) (hb (U ω)) (hc (U ω)) j hj hu

end LastIterate.Panel
