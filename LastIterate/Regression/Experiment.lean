module
public import LastIterate.Regression.Updates
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli

/-! Canonical n-sample experiments, with the supremum taken over all laws
on the square, not just the two witnesses used for the lower bound. -/
@[expose] public section
namespace LastIterate.Regression
open Set MeasureTheory ProbabilityTheory Scalar
noncomputable def start : State := ⟨1,by norm_num [I],le_rfl⟩
noncomputable def zero : State := ⟨0,by norm_num [I],by norm_num⟩
noncomputable def expected (μ : Measure Obs) [IsProbabilityMeasure μ] (m : Method) (η : ℝ) (n : ℕ) :=
  Chain.mean μ (step m η) (fun w ↦ excessRisk I μ loss (w:ℝ)) n start
noncomputable def worst (m : Method) (η : ℝ) (n : ℕ) := ⨆ μ : ProbabilityMeasure Obs, expected μ m η n
theorem regular (μ : Measure Obs) [IsProbabilityMeasure μ] :
    MomentLoss (-1) 1 μ loss (fun _ ↦ 2) := by
  refine ⟨?_,convex_loss,fun z ↦ ?_,by norm_num,measurable_const,memLp_const _,?_⟩
  · dsimp [loss]; fun_prop
  · simpa using lipschitz_loss z
  · refine ⟨0,zero.2,?_⟩
    apply (integrable_const (2:ℝ)).mono' (by unfold loss; fun_prop)
    exact .of_forall fun z ↦ by change ‖loss zero z‖≤2; rw [Real.norm_eq_abs,abs_of_nonneg (loss_range zero z).1]; exact (loss_range zero z).2
theorem risk_range (μ : Measure Obs) [IsProbabilityMeasure μ] (w : State) :
    populationRisk μ loss w ∈ Icc (0:ℝ) 2 := by
  refine ⟨integral_nonneg (fun z ↦ (loss_range w z).1),?_⟩
  exact (integral_mono ((regular μ).integrable w) (integrable_const 2) (fun z ↦ (loss_range w z).2)).trans_eq (by simp)
theorem exists_min (μ : Measure Obs) [IsProbabilityMeasure μ] :
    ∃ p : State, IsMinOn (populationRisk μ loss) I p := by
  have h : ContinuousOn (populationRisk μ loss) I :=
    continuousOn_iff_continuous_domRestrict.mpr (regular μ).risk_lipschitz.continuous
  obtain ⟨p,hp,hm⟩ := isCompact_Icc.exists_isMinOn ⟨(0:ℝ),zero.2⟩ h
  exact ⟨⟨p,hp⟩,hm⟩
theorem gap_range (μ : Measure Obs) [IsProbabilityMeasure μ] (w : State) :
    excessRisk I μ loss w ∈ Icc (0:ℝ) 2 := by
  obtain ⟨p,hp⟩ := exists_min μ
  rw [excessRisk,optimalRisk_eq_of_min p.2 hp]
  exact ⟨sub_nonneg.mpr (isMinOn_iff.mp hp _ w.2),by linarith [(risk_range μ p).1,(risk_range μ w).2]⟩
theorem gap_continuous (μ : Measure Obs) [IsProbabilityMeasure μ] :
    Continuous (fun w : State ↦ excessRisk I μ loss w) := (regular μ).risk_lipschitz.continuous.sub continuous_const

theorem expected_bounds (μ : Measure Obs) [IsProbabilityMeasure μ] (m : Method) (η : ℝ) (n : ℕ) :
    expected μ m η n ∈ Icc (0:ℝ) 2 := by
  let X := Chain.run (step m η) n start
  have hm : Measurable X := (Chain.run_meas (measurable_step m η) n).comp (measurable_const.prodMk measurable_id)
  have hi := test_int (ν:=Chain.law μ n) hm (gap_continuous μ).measurable
    (fun w ↦ (show ‖excessRisk I μ loss w‖≤2 by rw [Real.norm_eq_abs,abs_of_nonneg (gap_range μ w).1]; exact (gap_range μ w).2))
  exact ⟨integral_nonneg (fun z ↦ (gap_range μ (X z)).1),
    (integral_mono hi (integrable_const 2) (fun z ↦ (gap_range μ (X z)).2)).trans_eq (by simp)⟩
theorem le_worst (μ : Measure Obs) [IsProbabilityMeasure μ] (m : Method) (η : ℝ) (n : ℕ) :
    expected μ m η n ≤ worst m η n := by
  exact le_ciSup (f:=fun ν : ProbabilityMeasure Obs ↦ expected ν m η n)
    ⟨2,fun _ ⟨ν,hν⟩ ↦ hν ▸ (expected_bounds ν m η n).2⟩ (⟨μ,inferInstance⟩ : ProbabilityMeasure Obs)

theorem upper_cap (m : Method) (η : ℝ) (n : ℕ) : worst m η n≤2 := by
  let : Nonempty (ProbabilityMeasure Obs) := ⟨⟨Measure.dirac (zero,zero),inferInstance⟩⟩
  exact ciSup_le fun μ ↦ (expected_bounds μ m η n).2

/-- On a point mass the canonical iid path is the deterministic orbit.
This identity is proved by revealing samples, without identifying product
measures by any informal degeneracy argument. -/
theorem mean_dirac (z : Obs) (m : Method) (η : ℝ) {g : State → ℝ}
    (hg : Continuous g) (n : ℕ) (w : State) :
    Chain.mean (Measure.dirac z) (step m η) g n w = g ((step m η · z)^[n] w) := by
  obtain ⟨C,hC⟩ := compact_bound hg
  induction n generalizing w with
  | zero => rw [Chain.mean_zero]; rfl
  | succ n ih =>
    rw [Chain.mean_first _ hg.measurable hC (measurable_step m η)]
    simp only [integral_dirac,ih,Function.iterate_succ_apply]

end LastIterate.Regression
