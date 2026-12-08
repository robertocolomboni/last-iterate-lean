module

public import LastIterate.Rotation.Exchange
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

/-! # Conditional fresh-copy calculation at a fixed previous state -/
public section
namespace LastIterate.Rotation
open Set Filter MeasureTheory ProbabilityTheory
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
variable {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω}

/-- The exact second moment of the difference of two independent
identically distributed copies, with no zero-mean assumption. -/
theorem iid_distance_sq {X : Z → ℝ} (hX : MemLp X 2 μ) :
    (∫ q : Z × Z,(X q.2-X q.1)^2 ∂μ.prod μ) = 2*variance X μ := by
  have hi := hX.integrable (by norm_num)
  have h₂ := hX.comp_snd μ
  have h₁ := hX.comp_fst μ
  have hT : MemLp (fun q : Z × Z ↦ X q.2-X q.1) 2 (μ.prod μ) := h₂.sub h₁
  have hmean : (∫ q : Z × Z,X q.2-X q.1 ∂μ.prod μ)=0 := by
    rw [integral_sub (hi.comp_snd μ) (hi.comp_fst μ),integral_fun_snd,integral_fun_fst]
    simp
  have hv := variance_add_prod (ν := μ) hX.neg hX
  have eq : (fun q : Z × Z ↦ (-X) q.1+X q.2)=(fun q ↦ X q.2-X q.1) := by funext; simp; ring
  rw [eq,variance_eq_sub hT] at hv
  simp only [hmean,zero_pow (by decide : 2≠0),sub_zero,variance_neg,Pi.pow_apply] at hv
  simpa [two_mul] using hv

theorem cauchy_square_root {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hnf : ∀ ω,0≤f ω) (hng : ∀ ω,0≤g ω) :
    (∫ ω,f ω*g ω ∂P) ≤ Real.sqrt (∫ ω,f ω^2 ∂P)*Real.sqrt (∫ ω,g ω^2 ∂P) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hnf) (.of_forall hng) (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using h

namespace SampleLoss
variable {H : Set ℝ} {loss : ℝ → Z → ℝ} {L : Z → ℝ} (l : SampleLoss H μ loss L)
include l

omit [IsProbabilityMeasure μ] in
theorem gap_integrable {x : Ω → H} (hx : Measurable x) (u : H) {z : Ω → Z}
    (hz : Measurable z) (hL : MemLp (fun ω ↦ L (z ω)) 2 P)
    (hD : MemLp (fun ω ↦ |(x ω:ℝ)-u|) 2 P) :
    Integrable (fun ω ↦ loss (x ω) (z ω)-loss u (z ω)) P :=
  (hL.integrable_mul hD).mono' ((l.joint.comp (hx.prodMk hz)).sub
    (l.joint.comp (measurable_const.prodMk hz))).aestronglyMeasurable
    (.of_forall (fun ω ↦ l.gap_bound (x ω) u (z ω)))

theorem risk_gap_bound (x u : H) :
    |populationRisk μ loss x-populationRisk μ loss u| ≤ (∫ z,L z ∂μ)*|x.val-u.val| := by
  rw [populationRisk,populationRisk,← integral_sub (l.integrable_at x) (l.integrable_at u)]
  apply abs_integral_le_integral_abs.trans
  rw [← integral_mul_const]
  exact integral_mono ((l.integrable_at x).sub (l.integrable_at u)).abs
    ((l.second.integrable (by norm_num)).mul_const _) (l.gap_bound x u)

theorem risk_gap_integrable [IsProbabilityMeasure P] {x : Ω → H} (hx : Measurable x) (u : H)
    (hD : MemLp (fun ω ↦ |(x ω:ℝ)-u|) 2 P) :
    Integrable (fun ω ↦ populationRisk μ loss (x ω)-populationRisk μ loss u) P :=
  ((hD.integrable (by norm_num)).const_mul _).mono'
    (((l.risk_measurable.comp hx).sub_const _).aestronglyMeasurable) (.of_forall (fun ω ↦ l.risk_gap_bound _ u))

variable {η : ℝ} (hη : 0<η)

theorem update_dist_L2 (v u : H) : MemLp (fun z ↦ |(l.update η hη v z:ℝ)-u|) 2 μ := by
  have hm : Measurable (fun z ↦ (l.update η hη v z:ℝ)) :=
    measurable_subtype_coe.comp ((l.update_measurable hη).comp (measurable_const.prodMk measurable_id))
  apply ((l.second.const_mul η).add (memLp_const |v.val-u.val|)).mono' ((hm.sub_const u.val).norm.aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  simp only [Real.norm_eq_abs,abs_abs]
  exact (abs_sub_le ..).trans (add_le_add_left (l.update_move hη v z) _)

/-- For two fresh samples at a fixed v, Cauchy--Schwarz sees exactly
2 Var(Y) rather than the squared diameter of two separate moves. -/
theorem fixed_copy_cost (v : H) :
    (∫ q : Z × Z,L q.1*|(l.update η hη v q.2:ℝ)-l.update η hη v q.1| ∂μ.prod μ) ≤
      Real.sqrt 2*η*(∫ z,L z^2 ∂μ) := by
  let X (z : Z) := (l.update η hη v z:ℝ)-v
  have hX : MemLp X 2 μ := by
    apply (l.second.const_mul η).mono'
    · exact ((measurable_subtype_coe.comp ((l.update_measurable hη).comp
        (measurable_const.prodMk measurable_id))).sub_const v.val).aestronglyMeasurable
    · exact .of_forall (fun z ↦ l.update_move hη v z)
  have h₁ := l.second.comp_fst μ
  have h₂ : MemLp (fun q : Z × Z ↦ X q.2-X q.1) 2 (μ.prod μ) := (hX.comp_snd μ).sub (hX.comp_fst μ)
  have hCS := cauchy_square_root h₁ h₂.norm (fun q ↦ l.nonneg q.1) (fun q ↦ norm_nonneg _)
  have eq (q : Z × Z) : |(l.update η hη v q.2:ℝ)-l.update η hη v q.1|=‖X q.2-X q.1‖ := by
    simp [X,Real.norm_eq_abs]
  simp_rw [eq]
  apply hCS.trans
  simp only [Real.norm_eq_abs,sq_abs]
  rw [integral_fun_fst (fun z ↦ L z^2),iid_distance_sq hX]
  simp only [probReal_univ,one_smul]
  let A := ∫ z,L z^2 ∂μ
  have hA : 0≤A := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hsecond : (∫ z,(X z)^2 ∂μ) ≤ η^2*A := by
    rw [← integral_const_mul]
    apply integral_mono ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX)
      (((memLp_two_iff_integrable_sq l.second.aestronglyMeasurable).mp l.second).const_mul _)
    intro z
    have hm := l.update_move hη v z
    have hb := sq_le_sq' (neg_le_of_abs_le hm) (le_of_abs_le hm)
    simpa [X,mul_pow] using hb
  have hv : variance X μ ≤ η^2*A := by
    rw [variance_eq_sub hX]
    exact (sub_le_self _ (sq_nonneg _)).trans hsecond
  calc
    Real.sqrt A * Real.sqrt (2*variance X μ) ≤ Real.sqrt A * Real.sqrt (2*(η^2*A)) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_mul (sq_nonneg η),Real.sqrt_sq hη.le]
      rw [show Real.sqrt A*(Real.sqrt 2*(η*Real.sqrt A))=Real.sqrt 2*η*(Real.sqrt A)^2 by ring,
        Real.sq_sqrt hA]

end SampleLoss
end LastIterate.Rotation
