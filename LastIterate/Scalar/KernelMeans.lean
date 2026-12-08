module
public import LastIterate.Scalar.FiniteChain

/-! A comparison process that starts from an independently sampled invariant
law retains that law for any remaining horizon. The pointwise ordered
coupling uses common future observations, even for two distinct maps. -/
@[expose] public section
namespace LastIterate.Scalar.Chain
open MeasureTheory Set
variable {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z] {T Q : S → Z → S}
variable (μ : Measure Z) [IsProbabilityMeasure μ]

theorem mean_meas {g : S → ℝ} (hm : Measurable g) (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (n : ℕ) :
    Measurable (mean μ T g n) :=
  (hm.comp (run_meas hT n)).stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace S] in
theorem mean_bound {g : S → ℝ} {C : ℝ} (hb : ∀ x, ‖g x‖≤C) (n : ℕ) (x : S) :
    ‖mean μ T g n x‖≤C := by
  apply (norm_integral_le_of_norm_le (integrable_const C) (.of_forall fun z ↦ hb (run T n x z))).trans_eq
  simp

theorem mean_stationary {g : S → ℝ} (hm : Measurable g) {C : ℝ} (hb : ∀ x, ‖g x‖≤C)
    (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (π : Measure S) [IsProbabilityMeasure π]
    (hπ : (π.prod μ).map (fun q ↦ T q.1 q.2)=π) (n : ℕ) :
    (∫ x,mean μ T g n x ∂π) = ∫ x,g x ∂π := by
  induction n with
  | zero => simp only [mean_zero]
  | succ n ih =>
    let f := mean μ T g n
    have hf : Measurable f := mean_meas μ hm hT n
    have hi : Integrable (fun q : S × Z ↦ f (T q.1 q.2)) (π.prod μ) :=
      (integrable_const C).mono' (hf.comp hT).aestronglyMeasurable (.of_forall fun q ↦ mean_bound μ hb n _)
    simp_rw [mean_first μ hm hb hT n]
    calc _ = ∫ q,f (T q.1 q.2) ∂π.prod μ := (integral_prod _ hi).symm
         _ = ∫ x,f x ∂(π.prod μ).map (fun q ↦ T q.1 q.2) := (integral_map hT.aemeasurable hf.aestronglyMeasurable).symm
         _ = _ := by rw [hπ]; exact ih

omit [MeasurableSpace S] [MeasurableSpace Z] in
theorem coupled_order [Preorder S] (h : ∀ x y, x≤y → ∀ z,T x z≤Q y z) (n : ℕ) (z : Fin n → Z)
    {x y : S} (hxy : x≤y) : run T n x z ≤ run Q n y z := by
  induction n with
  | zero => exact hxy
  | succ n ih => exact h _ _ (ih _) _

theorem after_entry [Preorder S] {g : S → ℝ} (hm : Measurable g) (hg : Monotone g) {C : ℝ} (hb : ∀ x, ‖g x‖≤C)
    (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (hQ : Measurable (fun q : S × Z ↦ Q q.1 q.2))
    (h : ∀ x y,x≤y → ∀ z,T x z≤Q y z) (π : Measure S) [IsProbabilityMeasure π]
    (hπ : (π.prod μ).map (fun q ↦ Q q.1 q.2)=π) {x : S} (hf : ∀ᵐ y ∂π,x≤y) (n : ℕ) :
    mean μ T g n x ≤ ∫ y,g y ∂π := by
  have hI (U : S → Z → S) (hU : Measurable (fun q : S × Z ↦ U q.1 q.2)) (v : S) :
      Integrable (fun z ↦ g (run U n v z)) (law μ n) := (integrable_const C).mono'
        (hm.comp ((run_meas hU n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (.of_forall fun _ ↦ hb _)
  have hi : Integrable (mean μ Q g n) π := (integrable_const C).mono'
    (mean_meas μ hm hQ n).aestronglyMeasurable (.of_forall fun y ↦ mean_bound μ hb n y)
  have hh := integral_mono_ae (integrable_const (mean μ T g n x)) hi (hf.mono fun y hy ↦
    integral_mono (hI T hT x) (hI Q hQ y) (fun z ↦ hg (coupled_order h n z hy)))
  simpa only [mean_stationary μ hm hb hQ π hπ,integral_const,probReal_univ,one_smul] using hh

end LastIterate.Scalar.Chain
