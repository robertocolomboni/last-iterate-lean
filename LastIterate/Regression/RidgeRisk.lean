module
public import LastIterate.Regression.Ridge

/-! Identifying a genuine held-out observation in the finite iid product
turns the deterministic ridge stability sum into its O(1/n) risk bound. -/
@[expose] public section
namespace LastIterate.Regression.Statistical
open Set MeasureTheory Regression Scalar
variable {n : ℕ}

theorem int_loss {T : Type*} [MeasurableSpace T] {P : Measure T} [IsFiniteMeasure P]
    {f : T → State} {g : T → Obs} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun t ↦ loss (f t) (g t)) P := by
  apply (integrable_const (2:ℝ)).mono'
  · unfold loss;fun_prop
  · exact .of_forall fun t ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (loss_range _ _).1];exact (loss_range _ _).2

theorem delete_expectation (μ : Measure Obs) [IsProbabilityMeasure μ] (i : Fin (n+1)) :
    (∫ z,loss (ridge (z ∘ i.succAbove)) (z i) ∂Chain.law μ (n+1)) =
      ∫ z,populationRisk μ loss (ridge z) ∂Chain.law μ n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Obs) i
  let f (q : Obs × (Fin n → Obs)) := loss (ridge q.2) q.1
  have he : MeasurePreserving e (Chain.law μ (n+1)) (μ.prod (Chain.law μ n)) := measurePreserving_piFinSuccAbove ..
  have hsplit (z : Fin (n+1) → Obs) : e z=(z i,z ∘ i.succAbove) := by rfl
  have hi : Integrable f (μ.prod (Chain.law μ n)) := int_loss (ridge_measurable.comp measurable_snd) measurable_fst
  have h := (he.integral_comp' f).trans (integral_prod_symm _ hi)
  simpa only [hsplit,f,populationRisk] using h

theorem comparator_expectation (μ : Measure Obs) [IsProbabilityMeasure μ] (i : Fin (n+1)) (v : State) :
    (∫ z,loss v (z i) ∂Chain.law μ (n+1)) = populationRisk μ loss v := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Obs) i
  let f (q : Obs × (Fin n → Obs)) := loss v q.1
  have he : MeasurePreserving e (Chain.law μ (n+1)) (μ.prod (Chain.law μ n)) := measurePreserving_piFinSuccAbove ..
  have hsplit (z : Fin (n+1) → Obs) : e z=(z i,z ∘ i.succAbove) := by rfl
  have hi : Integrable f (μ.prod (Chain.law μ n)) := int_loss measurable_const measurable_fst
  have h := (he.integral_comp' f).trans (integral_prod _ hi)
  simpa [hsplit,f,populationRisk] using h

theorem ridge_upper (μ : Measure Obs) [IsProbabilityMeasure μ] (n : ℕ) :
    (∫ z,excessRisk I μ loss (ridge z) ∂Chain.law μ n)≤9/(2*(n+1)) := by
  obtain ⟨v,hv⟩ := exists_min μ
  have hbound (z : Fin (n+1) → Obs) := ridge_pseudo_regret z v
  let h (i : Fin (n+1)) (z : Fin (n+1) → Obs) := loss (ridge (z ∘ i.succAbove)) (z i)
  let f (i : Fin (n+1)) (z : Fin (n+1) → Obs) := loss v (z i)
  have hh i : Integrable (h i) (Chain.law μ (n+1)) := int_loss
    (ridge_measurable.comp (Measurable.of_eval (fun _ ↦ measurable_pi_apply _))) (measurable_pi_apply i)
  have hf i : Integrable (f i) (Chain.law μ (n+1)) := int_loss measurable_const (measurable_pi_apply i)
  have hb := integral_mono ((integrable_finsetSum _ (fun i _ ↦ hh i)).sub
    (integrable_finsetSum _ (fun i _ ↦ hf i))) (integrable_const (9/2:ℝ)) hbound
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (integrable_finsetSum _ (fun i _ ↦ hh i)) (integrable_finsetSum _ (fun i _ ↦ hf i)),
    integral_finsetSum _ (fun i _ ↦ hh i),integral_finsetSum _ (fun i _ ↦ hf i)] at hb
  simp only [h,f,delete_expectation,comparator_expectation,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,integral_const,probReal_univ,one_smul] at hb
  have hi : Integrable (fun z : Fin n → Obs ↦ populationRisk μ loss (ridge z)) (Chain.law μ n) := by
    apply (integrable_const (2:ℝ)).mono' (((regular μ).risk_lipschitz.continuous.measurable.comp ridge_measurable).aestronglyMeasurable)
    exact .of_forall fun z ↦ by change ‖populationRisk μ loss (ridge z)‖≤2;rw [Real.norm_eq_abs,abs_of_nonneg (risk_range μ _).1];exact (risk_range μ _).2
  simp only [excessRisk,optimalRisk_eq_of_min v.2 hv]
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hb]

end LastIterate.Regression.Statistical

