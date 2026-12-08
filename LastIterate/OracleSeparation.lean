module
public import LastIterate.ProximalOrbit
public import LastIterate.Lower.SmallStep
import all LastIterate.Lower.SmallStep

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.


 -/
public section
namespace LastIterate.OracleSeparation
open MeasureTheory Set
open scoped RealInnerProductSpace

def terminal (z : Bool) : ℝ := if z then 0 else 1

theorem is_sample_prox (z : Bool) :
    ProximalModelStep SmallStep.ray 1 1 0 (terminal z)
      (fun x ↦ SmallStep.signedLoss 1 x z) (fun x ↦ SmallStep.signedLoss 1 x z) := by
  have pp := SmallStep.coin_learning_problem (G := 1) zero_le_one
  refine ⟨le_rfl,?_,pp.sample_convex z,isMinOn_iff.mpr ?_,?_⟩
  · cases z <;> norm_num [terminal, SmallStep.ray]
  · intro x hx
    change 0 ≤ x at hx
    cases z <;> simp only [terminal,SmallStep.signedLoss,SmallStep.signedSlope, ite_true,ite_false,
      Bool.false_eq_true, sub_zero,Real.norm_eq_abs,sq_abs] <;> nlinarith only [hx,sq_nonneg (x-1),sq_nonneg x]
  · intro x hx
    exact ⟨by linarith only [(abs_le.mp (pp.sample_lipschitz x hx 0 le_rfl z)).1],le_rfl⟩

/-- From 0 on the ray, the adverse affine sample lowers its own loss yet
strictly raises the integrated population risk. This is a legitimate
exact proximal update with the same sample as the one being evaluated. -/
theorem sample_down_population_up :
    (∀ z, ProximalModelStep SmallStep.ray 1 1 0 (terminal z)
      (fun x ↦ SmallStep.signedLoss 1 x z) (fun x ↦ SmallStep.signedLoss 1 x z)) ∧
    SmallStep.coin {z | SmallStep.signedLoss 1 (terminal z) z < SmallStep.signedLoss 1 0 z ∧
      populationRisk SmallStep.coin (SmallStep.signedLoss 1) 0 <
        populationRisk SmallStep.coin (SmallStep.signedLoss 1) (terminal z)} = ENNReal.ofReal (1/4:ℝ) := by
  refine ⟨is_sample_prox, ?_⟩
  convert SmallStep.coin_adverse using 2
  ext z
  cases z <;> norm_num [SmallStep.coin_risk,SmallStep.signedLoss,SmallStep.signedSlope,terminal]

noncomputable def fair : Measure Bool :=
  ENNReal.ofReal (1/2:ℝ) • Measure.dirac true + ENNReal.ofReal (1/2:ℝ) • Measure.dirac false

theorem terminal_not_independent :
    ¬ ProbabilityTheory.IndepFun terminal (id : Bool → Bool) SmallStep.coin := by
  intro hind
  have h := hind.measure_inter_preimage_eq_mul {(1:ℝ)} {false}
    (measurableSet_singleton _) (measurableSet_singleton _)
  have he : terminal ⁻¹' {(1:ℝ)} = {false} := by ext b; cases b <;> norm_num [terminal]
  rw [he] at h
  change SmallStep.coin ({false} ∩ {false}) = SmallStep.coin {false} * SmallStep.coin {false} at h
  rw [inter_self,SmallStep.coin_adverse] at h
  have hh := congrArg ENNReal.toReal h
  norm_num [ENNReal.toReal_mul] at hh

instance : IsProbabilityMeasure fair where
  measure_univ := by
    simp only [fair,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

noncomputable def oracle (x : ℝ) (b : Bool) : ℝ := if x < 0 then (if b then 1 else -1) else 0

theorem oracle_unbiased_and_coefficients (x : ℝ) :
    (∫ b, oracle x b ∂fair) = 0 ∧ (∀ b, |oracle x b| ≤ 1) ∧
      RelativeSupport (Icc (-1:ℝ) 1) (fun _ ↦ 0) x (∫ b, oracle x b ∂fair) := by
  have h : (∫ b, oracle x b ∂fair) = 0 := by
    rw [fair,integral_add_measure]
    · by_cases hx : x < 0 <;> simp [oracle,hx,integral_smul_measure,smul_eq_mul]
    all_goals apply Integrable.smul_measure <;> simp
  refine ⟨h, fun b ↦ ?_, ?_⟩
  · cases b <;> by_cases hx : x < 0 <;> norm_num [oracle,hx]
  · rw [h]; intro y _; simp

theorem no_common_sample_representation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Ω → ℝ → ℝ) (gL gR : Ω → ℝ)
    (hleft : P {ω | gL ω = 1} = fair {b | oracle (-1/2) b = 1})
    (hright : ∀ᵐ ω ∂P, gR ω = 0) :
    ¬ (∀ᵐ ω ∂P, RelativeSupport (Icc (-1:ℝ) 1) (F ω) (-1/2) (gL ω) ∧
      RelativeSupport (Icc (-1:ℝ) 1) (F ω) (1/2) (gR ω)) := by
  rintro h
  have hnull : ∀ᵐ ω ∂P, ω ∉ {t | gL t = 1} := by
    filter_upwards [h,hright] with ω hw hr
    have hl := hw.1 (1/2) (by constructor <;> norm_num)
    have hu := hw.2 (-1/2) (by constructor <;> norm_num)
    intro he
    change gL ω = 1 at he
    rw [he] at hl
    rw [hr] at hu
    norm_num [Real.inner_apply] at hl hu
    linarith
  have hhalf : fair {b | oracle (-1/2) b = 1} = ENNReal.ofReal (1/2:ℝ) := by
    have he : {b | oracle (-1/2) b = 1} = {true} := by ext b; cases b <;> norm_num [oracle]
    simp [he,fair,Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hn : P {ω | gL ω = 1} = 0 := by simpa using (ae_iff.mp hnull)
  rw [hleft,hhalf] at hn
  norm_num at hn

end LastIterate.OracleSeparation
