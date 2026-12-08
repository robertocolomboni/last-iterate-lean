module

public import LastIterate.Lower.AffineTesting
public import LastIterate.Lower.WorstCase
import all LastIterate.Lower.SmallStep
import all LastIterate.Lower.AffineTesting
import Mathlib.Tactic.Positivity

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/

public section
namespace LastIterate.AffineMinimax
open MeasureTheory Set WorstCase AffineTesting
open scoped RealInnerProductSpace ENNReal

/-- No trajectory, update, adaptedness, or one-step assumption. The seed
and the full-sample output map depend only on the public input. -/
structure FullProcedure {d : ℕ} (p : PublicInput d) (n : ℕ) where
  seed : Seed
  output : Stream p seed n → p.H
  measurable : Measurable output

abbrev FullLearner (d n : ℕ) (_D _G : ℝ) := (p : PublicInput d) → FullProcedure p n

variable {d n : ℕ} {D G δ : ℝ}

noncomputable abbrev fullExperiment (A : FullLearner d n D G) (I : Instance d D G) :=
  (A I.publicProblem).seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.μ))

noncomputable abbrev fullExcess (A : FullLearner d n D G) (I : Instance d D G)
    (ω : Stream I.publicProblem.publicInput (A I.publicProblem).seed n) :=
  excessRisk I.publicProblem.H I.μ I.publicProblem.loss ((A I.publicProblem).output ω).val

/-- A nonnegative extended expectation remains meaningful for an unrestricted
learner on an unbounded feasible set, even without a finite first moment. -/
noncomputable def worstExpected (A : FullLearner d n D G) : ℝ≥0∞ :=
  ⨆ I : Instance d D G, ∫⁻ ω, ENNReal.ofReal (fullExcess A I ω) ∂fullExperiment A I

noncomputable def worstQuantile (A : FullLearner d n D G) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ I : Instance d D G, ENNReal.ofReal (SmallStep.upperQuantile (fullExperiment A I) (fullExcess A I) δ)

def segment (e : Ambient d) (D : ℝ) := (fun x : ℝ ↦ x • e) '' Icc (-D) D
theorem seg_convex (e : Ambient d) (D : ℝ) : Convex ℝ (segment e D) :=
  (convex_Icc (-D) D).linear_image (LinearMap.toSpanSingleton ℝ (Ambient d) e)

theorem seg_zero (e : Ambient d) {D : ℝ} (hD : 0 ≤ D) : (0 : Ambient d) ∈ segment e D :=
  ⟨0, ⟨by linarith,hD⟩,zero_smul ..⟩

theorem seg_coord {e : Ambient d} (he : ‖e‖=1) {w : Ambient d} (hw : w ∈ segment e D) :
    ⟪e,w⟫ ∈ Icc (-D) D := by
  obtain ⟨x,hx,rfl⟩ := hw
  simpa only [SmallStep.coord_line he] using hx

noncomputable abbrev affineLoss (e : Ambient d) (G : ℝ) (w : Ambient d) :=
  SmallStep.signedLoss G ⟪e,w⟫

theorem affine_data (e : Ambient d) (he : ‖e‖=1) (r : Bias) (hD : 0 ≤ D) (hG : 0 ≤ G) :
    PopulationLossOn (segment e D) (law r) (affineLoss e G) G := by
  refine ⟨?_,?_,?_,?_⟩
  · have hc : Continuous (fun w : segment e D ↦ ⟪e,(w:Ambient d)⟫) :=
      continuous_const.inner continuous_subtype_val
    exact ((measurable_of_finite (SmallStep.signedSlope G)).comp measurable_snd).mul
      (hc.measurable.comp measurable_fst)
  · intro z
    refine ⟨seg_convex e D, ?_⟩
    intro x _ y _ s t _ _ _
    simp only [affineLoss,SmallStep.signedLoss,inner_add_right,real_inner_smul_right,smul_eq_mul]
    exact le_of_eq (by ring)
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ z
    simp only [affineLoss,SmallStep.coord_line he,SmallStep.signedLoss,← mul_sub,abs_mul,
      ← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
    cases z <;> simp [SmallStep.signedSlope,abs_of_nonneg hG]
  · refine ⟨0,seg_zero e hD,?_⟩
    simp [affineLoss]

theorem affine_risk (e : Ambient d) (G : ℝ) (r : Bias) (w : Ambient d) :
    populationRisk (law r) (affineLoss e G) w = r.val * G * ⟪e,w⟫ := by
  rw [populationRisk,law,integral_add_measure]
  · simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (weight_nonneg _ _)]
    simp [affineLoss,SmallStep.signedLoss,SmallStep.signedSlope,weight]
    ring
  all_goals apply Integrable.smul_measure <;> simp

def sideBias (r : Bias) (s : Bool) := if s then r else flip r
def endCoord (D : ℝ) (s : Bool) := if s then -D else D

theorem endpoint_mem (e : Ambient d) (hD : 0 ≤ D) (s : Bool) : endCoord D s • e ∈ segment e D := by
  refine ⟨endCoord D s, ?_,rfl⟩
  cases s <;> simp [endCoord,hD]

theorem endpoint_min (e : Ambient d) (he : ‖e‖=1) (r : Bias) (hr : 0 ≤ r.val)
    (hG : 0 ≤ G) (s : Bool) :
    IsMinOn (populationRisk (law (sideBias r s)) (affineLoss e G)) (segment e D) (endCoord D s • e) := by
  apply isMinOn_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  simp only [affine_risk,SmallStep.coord_line he]
  rcases hx with ⟨hlo,hhi⟩
  cases s <;> simp only [sideBias,endCoord,Bool.false_eq_true,↓reduceIte,AffineTesting.flip]
  · nlinarith only [mul_nonneg (mul_nonneg hr hG) (sub_nonneg.mpr hhi)]
  · exact mul_le_mul_of_nonneg_left hlo (mul_nonneg hr hG)

/-- For positive separation the displayed minimizer is the only one, at
exact distance D from the prescribed zero initialization. -/
theorem endpoints_exact (e : Ambient d) (he : ‖e‖=1) (r : Bias) (hr : 0 < r.val)
    (hD : 0 ≤ D) (hG : 0 < G) (s : Bool) :
    riskMinimizers (segment e D) (law (sideBias r s)) (affineLoss e G) = {endCoord D s • e} ∧
    dist (0 : Ambient d) (endCoord D s • e) = D := by
  have he' := endpoint_mem e hD s
  have hm := endpoint_min (D:=D) e he r hr.le hG.le s
  constructor
  · ext w
    constructor
    · rintro ⟨⟨x,_,rfl⟩,hx⟩
      change populationRisk _ _ (x • e) = optimalRisk _ _ _ at hx
      rw [optimalRisk_eq_of_min he' hm,affine_risk,affine_risk,SmallStep.coord_line he,SmallStep.coord_line he] at hx
      have hb : (sideBias r s).val * G ≠ 0 := mul_ne_zero (by cases s <;> simp [sideBias,AffineTesting.flip,hr.ne']) hG.ne'
      rw [mul_left_cancel₀ hb hx]
      exact mem_singleton _
    · rintro (rfl : w = _)
      exact ⟨he',(optimalRisk_eq_of_min he' hm).symm⟩
  · cases s <;> simp [endCoord,norm_smul,he,abs_of_nonneg hD]

noncomputable abbrev segmentProblem (e : Ambient d) (D G : ℝ) (hD : 0≤D) : Problem d where
  samples := ⟨Bool,inferInstance⟩
  H := segment e D
  loss := affineLoss e G
  start := ⟨0,seg_zero e hD⟩

noncomputable def affineInstance (e : Ambient d) (he : ‖e‖=1) (r : Bias) (hr : 0≤r.val)
    (hD : 0≤D) (hG : 0≤G) (s : Bool) : Instance d D G := by
  have hm := endpoint_min (D:=D) e he r hr hG s
  have he' := endpoint_mem e hD s
  refine ⟨segmentProblem e D G hD,law (sideBias r s),inferInstanceAs (IsProbabilityMeasure (law _)),
    affine_data e he _ hD hG,(SmallStep.line_isometry he).isClosedEmbedding.isClosedMap _ isClosed_Icc,
    seg_convex e D,⟨_,he',hm⟩,?_⟩
  have hmem : endCoord D s • e ∈ riskMinimizers (segment e D) (law (sideBias r s)) (affineLoss e G) :=
    ⟨he',(optimalRisk_eq_of_min he' hm).symm⟩
  apply le_trans (Metric.infDist_le_dist_of_mem hmem)
  change dist (0 : Ambient d) (endCoord D s • e) ≤ D
  cases s <;> simp [endCoord,norm_smul,he,abs_of_nonneg hD]

theorem affine_excess (e : Ambient d) (he : ‖e‖=1) (r : Bias) (hr : 0 ≤ r.val)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (s : Bool) (w : Ambient d) :
    excessRisk (segment e D) (law (sideBias r s)) (affineLoss e G) w =
    (if s then D+⟪e,w⟫ else D-⟪e,w⟫) * (r.val*G) := by
  rw [excessRisk, optimalRisk_eq_of_min (endpoint_mem e hD s) (endpoint_min e he r hr hG s),
    affine_risk,affine_risk,SmallStep.coord_line he]
  cases s <;> simp [sideBias,endCoord,AffineTesting.flip] <;> ring

/-- For the very same full-sample learner and seed, one of the two actual
instances puts strictly more than δ on excess ≥ DGρ. Its complete excess
variable is measurable, nonnegative and bounded. -/
theorem hard_instance (hd : 0 < d) (hn : 0 < n) (hD : 0 < D) (hG : 0 < G)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (A : FullLearner d n D G) :
    let q := D*G*separation n δ
    ∃ I : Instance d D G, Measurable (fullExcess A I) ∧
      (∀ ω, fullExcess A I ω ∈ Icc 0 (2*q)) ∧
      δ < (fullExperiment A I).real {ω | q ≤ fullExcess A I ω} := by
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hd
  let r := chosen n δ
  have hr : 0 ≤ r.val := (separation_bounds ..).1
  let p := segmentProblem e D G hD.le
  let a := A p
  let I (s : Bool) := affineInstance e he r hr hD.le hG.le s
  let X (ω : Stream p.publicInput a.seed n) := ⟪e,(a.output ω : Ambient d)⟫
  have hX : Measurable X := ((continuous_const.inner continuous_subtype_val).measurable).comp a.measurable
  have hXB (ω) : X ω ∈ Icc (-D) D := seg_coord he (a.output ω).2
  let E := {ω | 0 ≤ X ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hX
  have herr := lt_of_lt_of_le (chosen_error_strict hn hδ hδ') (seeded_testing a.seed.law r n E hE)
  have hex (s : Bool) (ω : Stream p.publicInput a.seed n) : fullExcess A (I s) ω =
      (if s then D+X ω else D-X ω) * (r.val*G) := affine_excess e he r hr hD.le hG.le s _
  let event (s : Bool) := if s then E else Eᶜ
  have hevent : ∃ s : Bool, δ < (fullExperiment A (I s)).real (event s) := by
    rcases lt_max_iff.mp herr with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨s,hs⟩ := hevent
  refine ⟨I s,?_,?_,?_⟩
  · cases s <;> simp only [funext (hex _),Bool.false_eq_true,↓reduceIte]
    · exact (measurable_const.sub hX).mul measurable_const
    · exact (measurable_const.add hX).mul measurable_const
  · intro ω
    change _ ∈ Icc 0 (2*(D*G*r.val))
    rw [hex s ω]
    obtain ⟨hlo,hhi⟩ := hXB ω
    have hrg := mul_nonneg hr hG.le
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte,mem_Icc] <;> constructor <;>
      nlinarith only [mul_nonneg hrg (show 0 ≤ D+X ω by linarith),
        mul_nonneg hrg (show 0 ≤ D-X ω by linarith)]
  · apply lt_of_lt_of_le hs (measureReal_mono ?_)
    intro ω hω
    change D*G*r.val ≤ _
    rw [hex s ω]
    cases s
    · have hh : X ω ≤ 0 := le_of_not_ge (show ¬ 0 ≤ X ω from hω)
      simp only [Bool.false_eq_true,↓reduceIte]
      nlinarith only [mul_nonneg (mul_nonneg hr hG.le) (neg_nonneg.mpr hh)]
    · have hh : 0 ≤ X ω := hω
      simp only [↓reduceIte]
      nlinarith only [mul_nonneg (mul_nonneg hr hG.le) hh]

private theorem attainable_quantile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {δ q B : ℝ} (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) (hb : ∀ ω, f ω ≤ B) (h : δ < P.real {ω | q ≤ f ω}) :
    q ≤ SmallStep.upperQuantile P f δ := by
  apply le_csInf
  · refine ⟨B,hB,?_⟩
    have he : {ω | f ω ≤ B} = univ := eq_univ_of_forall hb
    rw [he,probReal_univ]; linarith
  · intro z hz
    by_contra! hh
    have hsub : {ω | q ≤ f ω} ⊆ {ω | f ω ≤ z}ᶜ := fun _ h₁ h₂ ↦ (not_le.mpr hh) (h₁.trans h₂)
    have hm := measureReal_mono (μ:=P) hsub
    rw [probReal_compl_eq_one_sub (measurableSet_le hf measurable_const)] at hm
    linarith only [hm,h,hz.2]

theorem performance_lower (hd : 0 < d) (hn : 0 < n) (hD : 0 < D) (hG : 0 < G)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (A : FullLearner d n D G) :
    ENNReal.ofReal ((D*G*separation n δ)*δ) ≤ worstExpected (D:=D) (G:=G) A ∧
    ENNReal.ofReal (D*G*separation n δ) ≤ worstQuantile (D:=D) (G:=G) A δ := by
  obtain ⟨I,hm,hb,h⟩ := hard_instance hd hn hD hG hδ hδ' A
  let f := fullExcess A I
  let P := fullExperiment A I
  let q := D*G*separation n δ
  have hq : 0≤q := mul_nonneg (mul_nonneg hD.le hG.le) (separation_bounds ..).1
  have hi : Integrable f P := by
    apply (integrable_const (2*q)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun ω ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb ω).1] using (hb ω).2)
  have hnneg : 0 ≤ᵐ[P] f := ae_of_all _ fun ω ↦ (hb ω).1
  constructor
  · apply le_trans _ (le_iSup (fun J : Instance d D G ↦ ∫⁻ ω, ENNReal.ofReal (fullExcess A J ω) ∂fullExperiment A J) I)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnneg]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h.le hq).trans
      (mul_meas_ge_le_integral_of_nonneg hnneg hi q))
  · apply le_trans _ (le_iSup (fun J : Instance d D G ↦ ENNReal.ofReal
      (SmallStep.upperQuantile (fullExperiment A J) (fullExcess A J) δ)) I)
    exact ENNReal.ofReal_le_ofReal (attainable_quantile P hm hδ.le (by positivity : 0 ≤ 2*q)
      (fun ω ↦ (hb ω).2) h)

/-- The manuscript's per-learner statistical lower bound. The two-law
experiment and its numerical rate are established before taking the
infimum over learners. -/
theorem per_learner_statistical_lower (hd : 0 < d) (hn : 0 < n) (hD : 0 < D) (hG : 0 < G)
    (A : FullLearner d n D G) :
    ENNReal.ofReal (D*G/(32*Real.sqrt n)) ≤ worstExpected (D:=D) (G:=G) A ∧
    ∀ δ : ℝ,0<δ → δ≤1/8 →
      ENNReal.ofReal (D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))/8) ≤
        worstQuantile (D:=D) (G:=G) A δ := by
  constructor
  · apply le_trans _ (performance_lower hd hn hD hG (by norm_num : (0:ℝ)<1/8) le_rfl A).1
    apply ENNReal.ofReal_le_ofReal
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hN : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by linarith)
    have h1 : 1/Real.sqrt n ≤ 1 := (div_le_one hN).mpr ((Real.one_le_sqrt).mpr hn')
    have hl : 1 ≤ Real.log (1/(1/8 : ℝ)) := by
      have hr := log_inverse_lower (by norm_num : (0:ℝ)<1/8) le_rfl
      have hI := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
      have h8 : Real.log (8:ℝ) = 3*Real.log 2 := by convert Real.log_pow (2:ℝ) 3 using 1; norm_num
      norm_num at hI
      linarith
    have h2 : 1 / Real.sqrt n ≤ Real.sqrt (Real.log (1/(1/8:ℝ))/n) := by
      rw [Real.sqrt_div (by linarith)]
      exact div_le_div_of_nonneg_right ((Real.one_le_sqrt).mpr hl) hN.le
    have hm := mul_le_mul_of_nonneg_left (le_min h1 h2) (mul_nonneg hD.le hG.le)
    unfold separation
    convert mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ)≤1/32) using 1 <;> ring
  · intro δ hδ hδ'
    apply le_trans _ (performance_lower hd hn hD hG hδ hδ' A).2
    apply ENNReal.ofReal_le_ofReal
    convert mul_le_mul_of_nonneg_left (separation_rate hn hδ hδ') (mul_nonneg hD.le hG.le) using 1; ring

/-- Lower halves of both minimax benchmarks, by taking the infimum of
the just-proved per-learner inequalities. -/
theorem sharp_affine (hd : 0 < d) (hn : 0 < n) (hD : 0 < D) (hG : 0 < G)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) :
    ENNReal.ofReal (D*G/(32*Real.sqrt n)) ≤ ⨅ A : FullLearner d n D G, worstExpected (D:=D) (G:=G) A ∧
    ENNReal.ofReal (D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))/8) ≤
      ⨅ A : FullLearner d n D G, worstQuantile (D:=D) (G:=G) A δ :=
  ⟨le_iInf (fun A ↦ (per_learner_statistical_lower hd hn hD hG A).1),
    le_iInf (fun A ↦ (per_learner_statistical_lower hd hn hD hG A).2 δ hδ hδ')⟩

end LastIterate.AffineMinimax
