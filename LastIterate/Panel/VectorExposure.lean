module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.L2Space

/-! Exposing the coordinates of a bounded independent vector sum on its
canonical product. The sample law is arbitrary. Conditional on a prefix,
the expected terminal norm is the mean over the untouched product tail. -/
@[expose] public section
namespace LastIterate.Panel.Exposure
open Set MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable (μ : Measure Z) [IsProbabilityMeasure μ] {H : Z → E}

noncomputable abbrev law (j : ℕ) := Measure.pi (fun _ : Fin j ↦ μ)
noncomputable def endpoint (H : Z → E) (v : E) {j : ℕ} (z : Fin j → Z) : E := v+∑ i,H (z i)
noncomputable def meanNorm (H : Z → E) (j : ℕ) (v : E) := ∫ z, ‖endpoint H v z‖ ∂law μ j

theorem endpoint_meas (h : Measurable H) (v : E) (j : ℕ) :
    Measurable (fun z : Fin j → Z ↦ endpoint H v z) :=
  measurable_const.add (Finset.measurable_sum _ fun i _ ↦ h.comp (measurable_pi_apply i))

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem endpoint_bound (h : ∀ z, ‖H z‖ ≤ 2) (v : E) {j : ℕ} (z : Fin j → Z) :
    ‖endpoint H v z‖ ≤ ‖v‖+2*j := by
  calc ‖endpoint H v z‖ ≤ ‖v‖+∑ i, ‖H (z i)‖ := (norm_add_le ..).trans (by gcongr; exact norm_sum_le ..)
       _ ≤ ‖v‖+∑ _ : Fin j, (2:ℝ) := by gcongr; apply h
       _ = _ := by simp; ring

omit [SecondCountableTopology E] in
/-- Continuous scalar tests are bounded on the compact range of possible
norms, even when the ambient vector space is not locally compact. -/
theorem test_int {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]
    {f : A → E} (hf : Measurable f) {R : ℝ} (hr : ∀ z, ‖f z‖ ≤ R)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun z ↦ g ‖f z‖) ν := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (K:=Icc 0 R) (continuous_abs.comp hg).continuousOn
  exact (integrable_const C).mono' (hg.measurable.comp hf.norm).aestronglyMeasurable
    (.of_forall (fun z ↦ hC (mem_image_of_mem _ ⟨norm_nonneg _,hr z⟩)))

theorem meanNorm_lip (h : Measurable H) (hb : ∀ z, ‖H z‖≤2) (j : ℕ) :
    LipschitzWith 1 (meanNorm μ H j) := by
  apply lipschitzWith_iff_dist_le_mul.mpr; intro v w
  have hi (v : E) : Integrable (fun z ↦ ‖endpoint H v z‖) (law μ j) :=
    test_int (ν:=law μ j) (endpoint_meas h v j) (endpoint_bound hb v) continuous_id
  simp only [meanNorm,Real.dist_eq,NNReal.coe_one,one_mul]
  rw [← integral_sub (hi v) (hi w)]
  apply (abs_integral_le_integral_abs).trans
  calc _ ≤ ∫ _ : Fin j → Z, dist v w ∂law μ j := by
         apply integral_mono ((hi v).sub (hi w)).abs (integrable_const _)
         intro z; simpa [endpoint,dist_eq_norm] using (abs_norm_sub_norm_le (endpoint H v z) (endpoint H w z))
       _ = _ := by simp

theorem split_test (h : Measurable H) (hb : ∀ z, ‖H z‖≤2) (v : E) (j : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ z, g ‖endpoint H v z‖ ∂law μ (j+1)) = ∫ t, ∫ z, g ‖endpoint H (v+H t) z‖ ∂law μ j ∂μ := by
  let A (a : Z × (Fin j → Z)) := v+H a.1 + ∑ i,H (a.2 i)
  have hm : Measurable A := (measurable_const.add (h.comp measurable_fst)).add
    (Finset.measurable_sum _ fun i _ ↦ h.comp ((measurable_pi_apply i).comp measurable_snd))
  have hr a : ‖A a‖ ≤ ‖v‖+2+2*j := (endpoint_bound hb (v+H a.1) a.2).trans
    (by gcongr; exact (norm_add_le ..).trans (add_le_add le_rfl (hb _)))
  let f (a : Z × (Fin j → Z)) := g ‖A a‖
  have hi : Integrable f (μ.prod (law μ j)) := test_int hm hr hg
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) ↦ μ) 0).integral_comp' f
  have hsplit : ∀ u : Fin (j+1) → Z, (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) 0) u =
      (u 0,fun i : Fin j ↦ u i.succ) := by intro u; ext <;> simp [Fin.tail]
  simpa only [hsplit,f,A,endpoint,Fin.sum_univ_succ,add_assoc] using he.trans (integral_prod _ hi)

end LastIterate.Panel.Exposure
