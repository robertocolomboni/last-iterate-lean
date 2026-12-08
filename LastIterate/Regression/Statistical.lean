module
public import LastIterate.Regression.StatisticalLaws

/-! Statistical minimax risk on the original square, not restricted to
fixed-step algorithms. Any measurable prediction rule, with any independent
random seed, must perform poorly on one of the two explicit bounded laws. -/
@[expose] public section
namespace LastIterate.Regression.Statistical
open Set MeasureTheory Regression Scalar
variable {U : Type*} [MeasurableSpace U] {P : Measure U} [IsProbabilityMeasure P] {n : ℕ}
abbrev Learner (U : Type*) [MeasurableSpace U] (n : ℕ) :=
  {A : U × (Fin n → Obs) → State // Measurable A}
noncomputable def experiment (P : Measure U) (A : Learner U n) (μ : ProbabilityMeasure Obs) : ℝ :=
  ∫ q,excessRisk I (μ : Measure Obs) loss (A.val q) ∂P.prod (Chain.law μ n)
noncomputable def worstRisk (P : Measure U) (A : Learner U n) : ℝ :=
  ⨆ μ : ProbabilityMeasure Obs,experiment P A μ
noncomputable def minimax (P : Measure U) (n : ℕ) : ℝ := ⨅ A : Learner U n,worstRisk P A

theorem gap_int {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν]
    (μ : Measure Obs) [IsProbabilityMeasure μ] {f : T → State} (hm : Measurable f) :
    Integrable (fun t ↦ excessRisk I μ loss (f t)) ν := by
  apply (integrable_const (2:ℝ)).mono' ((gap_continuous μ).measurable.comp hm).aestronglyMeasurable
  exact .of_forall fun t ↦ by change ‖excessRisk I μ loss (f t)‖≤2;rw [Real.norm_eq_abs,abs_of_nonneg (gap_range μ _).1];exact (gap_range μ _).2

theorem experiment_range (A : Learner U n) (μ : ProbabilityMeasure Obs) : experiment P A μ ∈ Icc (0:ℝ) 2 := by
  exact ⟨integral_nonneg (fun _ ↦ (gap_range _ _).1),(integral_mono (gap_int _ A.2) (integrable_const 2)
    (fun _ ↦ (gap_range _ _).2)).trans_eq (by simp)⟩

noncomputable def ridgeLearner : Learner U n := ⟨ridge ∘ Prod.snd,ridge_measurable.comp measurable_snd⟩
theorem upper (μ : ProbabilityMeasure Obs) : experiment P (ridgeLearner (U:=U) (n:=n)) μ≤9/(2*(n+1)) := by
  unfold experiment;change (∫ q : U × (Fin n → Obs),(fun z ↦ excessRisk I (μ:Measure Obs) loss (ridge z)) q.2
    ∂P.prod (Chain.law μ n))≤_
  rw [integral_fun_snd (fun z : Fin n → Obs ↦ excessRisk I (μ:Measure Obs) loss (ridge z)),probReal_univ,one_smul]
  exact ridge_upper _ _

noncomputable def witness (n : ℕ) (hn : 0<n) (b : Bool) : ProbabilityMeasure Obs :=
  ⟨testLaw (mass n hn) b,inferInstance⟩

theorem lower (A : Learner U n) (hn : 0<n) :
    ∃ b : Bool, 1/(800*n)≤experiment P A (witness n hn b) := by
  let p := mass n hn
  let x : Fin n → Obs := fun _ ↦ base
  let B b (u : U) := excessRisk I (testLaw p b) loss (A.val (u,x))
  have hi (b) : Integrable (B b) P := gap_int _ (A.2.comp (measurable_id.prodMk measurable_const))
  have hatom (b) : (∫ u,B b u ∂P)/2≤experiment P A (witness n hn b) := by
    let μ := testLaw p b
    let f (z : U × (Fin n → Obs)) := excessRisk I μ loss (A.val z)
    have hInt : Integrable f (P.prod (Chain.law μ n)) := gap_int _ A.2
    change _≤∫ q,f q ∂P.prod (Chain.law μ n)
    rw [integral_prod_symm _ hInt]
    have h₀ z : 0≤∫ u,f (u,z) ∂P := integral_nonneg fun _ ↦ (gap_range μ _).1
    have hsub := integral_mono_measure (Measure.restrict_le_self (s := {x})) (Filter.Eventually.of_forall h₀) hInt.swap.integral_prod_left
    rw [integral_singleton,smul_eq_mul] at hsub
    have hprob := mul_le_mul_of_nonneg_right (base_sample hn b) (h₀ x)
    change _≤(Chain.law μ n).real {x}*(∫ u,f (u,x) ∂P) at hprob
    change (∫ u,f (u,x) ∂P)/2≤_
    linarith only [hprob,hsub]
  have hmean := integral_mono (integrable_const ((p:ℝ)/100)) ((hi false).add (hi true))
    (fun u ↦ paired_gap p (A.val (u,x)))
  simp only [integral_const,probReal_univ,one_smul,Pi.add_apply,integral_add (hi false) (hi true)] at hmean
  have hrel : (p:ℝ)/100=4*(1/(800*n)) := by dsimp [p,mass];ring
  by_contra! no
  linarith only [hatom false,hatom true,no false,no true,hmean,hrel]

/-- For any independent seed space the minimax expected excess has the
same scalar parametric order. The upper learner is the actual constrained
regularized ERM and does not depend on the data distribution. -/
theorem statistical_comparison (P : Measure U) [IsProbabilityMeasure P] (hn : 0<n) :
    1/(800*n)≤minimax P n ∧ minimax P n≤9/(2*(n+1)) := by
  let : Nonempty (ProbabilityMeasure Obs) := ⟨witness n hn false⟩
  let : Nonempty (Learner U n) := ⟨ridgeLearner⟩
  have hbd (A : Learner U n) : BddAbove (range (experiment P A)) := ⟨2,fun _ ⟨μ,he⟩ ↦ he ▸ (experiment_range A μ).2⟩
  have hlow (A : Learner U n) : 1/(800*n)≤worstRisk P A := by
    obtain ⟨b,hb⟩ := lower (P:=P) A hn
    exact hb.trans (le_ciSup (hbd A) (witness n hn b))
  refine ⟨le_ciInf hlow,(ciInf_le (f := worstRisk P) ⟨_,fun _ ⟨A,he⟩ ↦ he ▸ hlow A⟩ ridgeLearner).trans ?_⟩
  exact ciSup_le fun μ ↦ upper μ

end LastIterate.Regression.Statistical

