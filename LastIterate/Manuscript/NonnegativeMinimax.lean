module
public import LastIterate.Manuscript.NonnegativeSharp
import all LastIterate.Manuscript.NonnegativeSharp
import all LastIterate.Lower.AffineMinimax
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.MinimaxUpper

/-! The additional manuscript sentence about the NONNEGATIVE statistical
minimax class. Shift the single two-point affine public problem by DG;
the real population objective shifts by DG and its excess is unchanged.
The infimum is over full learners defined only on this restricted class. -/
public section
namespace LastIterate.Nonnegative
open Set MeasureTheory WorstCase AffineTesting AffineMinimax
open scoped RealInnerProductSpace ENNReal
variable {d n : ℕ} {D G : ℝ}

abbrev FullLearner (d n : ℕ) (_D _G : ℝ) := (p : Input d) → FullProcedure p.val n

noncomputable abbrev fullExperiment (A : FullLearner d n D G) (I : RestrictedInstance d D G) :=
  (A I.input).seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.val.μ))
noncomputable abbrev fullExcess (A : FullLearner d n D G) (I : RestrictedInstance d D G)
    (ω : Stream I.input.val (A I.input).seed n) :=
  excessRisk I.val.publicProblem.H I.val.μ I.val.publicProblem.loss ((A I.input).output ω).val
noncomputable def worstExpected (A : FullLearner d n D G) : ℝ≥0∞ :=
  ⨆ I : RestrictedInstance d D G,∫⁻ ω,ENNReal.ofReal (fullExcess A I ω) ∂fullExperiment A I
noncomputable def worstQuantile (A : FullLearner d n D G) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ I : RestrictedInstance d D G,ENNReal.ofReal (SmallStep.upperQuantile (fullExperiment A I) (fullExcess A I) δ)

noncomputable abbrev shiftedLoss (e : Ambient d) (D G : ℝ) (w : Ambient d) (z : Bool) :=
  affineLoss e G w z+D*G

noncomputable abbrev shiftedProblem (e : Ambient d) (D G : ℝ) (hD : 0≤D) : Problem d where
  samples := ⟨Bool,inferInstance⟩
  H := segment e D
  loss := shiftedLoss e D G
  start := ⟨0,seg_zero e hD⟩

theorem shifted_nonnegative (e : Ambient d) (he : ‖e‖=1) (hD : 0≤D) (hG : 0≤G) :
    nonnegativeLosses (shiftedProblem e D G hD).publicInput := by
  intro w z
  obtain ⟨hlo,hhi⟩ := seg_coord he w.2
  change 0≤SmallStep.signedSlope G z*⟪e,(w:Ambient d)⟫+D*G
  cases z <;> simp only [SmallStep.signedSlope,Bool.false_eq_true,↓reduceIte] <;>
    nlinarith only [mul_nonneg hG (show 0≤D+⟪e,(w:Ambient d)⟫ by linarith),
      mul_nonneg hG (show 0≤D-⟪e,(w:Ambient d)⟫ by linarith)]

theorem shifted_risk (e : Ambient d) (D G : ℝ) (r : Bias) (w : Ambient d) :
    populationRisk (law r) (shiftedLoss e D G) w=populationRisk (law r) (affineLoss e G) w+D*G := by
  unfold populationRisk
  change (∫ z,affineLoss e G w z+D*G ∂law r)=(∫ z,affineLoss e G w z ∂law r)+D*G
  rw [integral_add Integrable.of_finite (integrable_const _),integral_const,probReal_univ,one_smul]

theorem shifted_min (e : Ambient d) (he : ‖e‖=1) (r : Bias) (hr : 0≤r.val)
    (hG : 0≤G) (s : Bool) :
    IsMinOn (populationRisk (law (sideBias r s)) (shiftedLoss e D G)) (segment e D) (endCoord D s•e) := by
  apply isMinOn_iff.mpr
  intro w hw
  rw [shifted_risk,shifted_risk]
  linarith only [isMinOn_iff.mp (endpoint_min e he r hr hG s) w hw]

theorem shifted_segment_closed (e : Ambient d) (he : ‖e‖=1) (D : ℝ) :
    IsClosed (segment e D) := by
  exact (SmallStep.line_isometry he).isClosedEmbedding.isClosedMap _ isClosed_Icc

theorem shifted_endpoint_dist (e : Ambient d) (he : ‖e‖=1) (hD : 0≤D) (s : Bool) :
    dist (0:Ambient d) (endCoord D s•e)=D := by
  cases s <;> simp [endCoord,norm_smul,he,abs_of_nonneg hD]

noncomputable abbrev shiftedInstance (e : Ambient d) (he : ‖e‖=1) (r : Bias) (hr : 0≤r.val)
    (hD : 0≤D) (hG : 0≤G) (s : Bool) : Instance d D G := by
  let p := shiftedProblem e D G hD
  let μ := law (sideBias r s)
  let q := AffineMinimax.affine_data e he (sideBias r s) hD hG
  have hdata : PopulationLossOn p.H μ p.loss G := by
    refine ⟨q.joint_measurable.add measurable_const,?_,?_,?_⟩
    · intro z
      refine ⟨seg_convex e D,?_⟩
      intro x hx y hy a b ha hb hab
      have h := (q.sample_convex z).2 hx hy ha hb hab
      change affineLoss e G (a•x+b•y) z+D*G≤a*(affineLoss e G x z+D*G)+b*(affineLoss e G y z+D*G)
      simp only [smul_eq_mul] at h
      nlinarith only [h,congrArg (fun c : ℝ ↦ c*(D*G)) hab]
    · intro x hx y hy z
      change |affineLoss e G x z+D*G-(affineLoss e G y z+D*G)|≤G*‖x-y‖
      rw [show affineLoss e G x z+D*G-(affineLoss e G y z+D*G)=affineLoss e G x z-affineLoss e G y z by ring]
      exact q.sample_lipschitz x hx y hy z
    · obtain ⟨x,hx,hi⟩ := q.anchor
      exact ⟨x,hx,hi.add (integrable_const _)⟩
  have hmem := endpoint_mem e hD s
  have hmin := shifted_min (D:=D) e he r hr hG s
  refine ⟨p,μ,inferInstanceAs (IsProbabilityMeasure (law (sideBias r s))),hdata,
    shifted_segment_closed e he D,seg_convex e D,
    ⟨_,hmem,hmin⟩,?_⟩
  have hm : endCoord D s•e∈riskMinimizers (segment e D) μ (shiftedLoss e D G) :=
    ⟨hmem,(optimalRisk_eq_of_min hmem hmin).symm⟩
  apply (Metric.infDist_le_dist_of_mem hm).trans
  exact (shifted_endpoint_dist e he hD s).le

theorem shifted_excess (e : Ambient d) (he : ‖e‖=1) (r : Bias) (hr : 0≤r.val)
    (hD : 0≤D) (hG : 0≤G) (s : Bool) (w : Ambient d) :
    excessRisk (segment e D) (law (sideBias r s)) (shiftedLoss e D G) w=
      (if s then D+⟪e,w⟫ else D-⟪e,w⟫)*(r.val*G) := by
  rw [←affine_excess e he r hr hD hG s]
  rw [excessRisk,excessRisk,optimalRisk_eq_of_min (endpoint_mem e hD s) (shifted_min e he r hr hG s),
    optimalRisk_eq_of_min (endpoint_mem e hD s) (endpoint_min e he r hr hG s),shifted_risk,shifted_risk]
  ring

theorem shifted_hard_instance (hd : 0<d) (hn : 0<n) (hD : 0<D) (hG : 0<G) {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1/8) (A : FullLearner d n D G) :
    let q := D*G*separation n δ
    ∃ I : RestrictedInstance d D G,Measurable (fullExcess A I) ∧
      (∀ ω,fullExcess A I ω∈Icc 0 (2*q)) ∧
      δ<(fullExperiment A I).real {ω | q≤fullExcess A I ω} := by
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hd
  let r := chosen n δ
  have hr : 0≤r.val := (separation_bounds ..).1
  let p : Input d := ⟨(shiftedProblem e D G hD.le).publicInput,shifted_nonnegative e he hD.le hG.le⟩
  let a := A p
  let I (s : Bool) : RestrictedInstance d D G :=
    ⟨shiftedInstance e he r hr hD.le hG.le s,p.2⟩
  let X (ω : Stream p.val a.seed n) := ⟪e,(a.output ω:Ambient d)⟫
  have hX : Measurable X := (continuous_const.inner continuous_subtype_val).measurable.comp a.measurable
  have hXB (ω) : X ω∈Icc (-D) D := seg_coord he (a.output ω).2
  let E := {ω | 0≤X ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hX
  have herr := lt_of_lt_of_le (chosen_error_strict hn hδ hδ') (seeded_testing a.seed.law r n E hE)
  have hex (s : Bool) (ω : Stream p.val a.seed n) : fullExcess A (I s) ω=
      (if s then D+X ω else D-X ω)*(r.val*G) := shifted_excess e he r hr hD.le hG.le s _
  let event (s : Bool) := if s then E else Eᶜ
  have hevent : ∃ s : Bool,δ<(fullExperiment A (I s)).real (event s) := by
    rcases lt_max_iff.mp herr with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨s,hs⟩ := hevent
  refine ⟨I s,?_,?_,?_⟩
  · cases s <;> simp only [funext (hex _),Bool.false_eq_true,↓reduceIte]
    · exact (measurable_const.sub hX).mul measurable_const
    · exact (measurable_const.add hX).mul measurable_const
  · intro ω
    change _∈Icc 0 (2*(D*G*r.val))
    rw [hex s ω]
    obtain ⟨hlo,hhi⟩ := hXB ω
    have hrg := mul_nonneg hr hG.le
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte,mem_Icc] <;> constructor <;>
      nlinarith only [mul_nonneg hrg (show 0≤D+X ω by linarith),
        mul_nonneg hrg (show 0≤D-X ω by linarith)]
  · apply lt_of_lt_of_le hs (measureReal_mono ?_)
    intro ω hω
    change D*G*r.val≤_
    rw [hex s ω]
    cases s
    · have hh : X ω≤0 := le_of_not_ge (show ¬0≤X ω from hω)
      simp only [Bool.false_eq_true,↓reduceIte]
      nlinarith only [mul_nonneg (mul_nonneg hr hG.le) (neg_nonneg.mpr hh)]
    · have hh : 0≤X ω := hω
      simp only [↓reduceIte]
      nlinarith only [mul_nonneg (mul_nonneg hr hG.le) hh]

theorem restricted_performance (hd : 0<d) (hn : 0<n) (hD : 0<D) (hG : 0<G)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8) (A : FullLearner d n D G) :
    ENNReal.ofReal ((D*G*separation n δ)*δ)≤worstExpected (D:=D) (G:=G) A ∧
      ENNReal.ofReal (D*G*separation n δ)≤worstQuantile (D:=D) (G:=G) A δ := by
  obtain ⟨I,hm,hb,h⟩ := shifted_hard_instance hd hn hD hG hδ hδ' A
  let f := fullExcess A I
  let P := fullExperiment A I
  let q := D*G*separation n δ
  have hq : 0≤q := mul_nonneg (mul_nonneg hD.le hG.le) (separation_bounds ..).1
  let _ : IsProbabilityMeasure P := by
    let m : Measure I.input.val.samples.carrier := I.val.μ
    let _ : IsProbabilityMeasure m := I.val.probability
    change IsProbabilityMeasure ((A I.input).seed.law.prod (Measure.pi (fun _ : Fin n ↦ m)))
    infer_instance
  have hi : Integrable f P := by
    apply (integrable_const (2*q)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun ω ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb ω).1] using (hb ω).2)
  have hnneg : 0≤ᵐ[P] f := ae_of_all _ fun ω ↦ (hb ω).1
  constructor
  · apply le_trans _ (le_iSup (fun J : RestrictedInstance d D G ↦ ∫⁻ ω,ENNReal.ofReal (fullExcess A J ω) ∂fullExperiment A J) I)
    rw [←ofReal_integral_eq_lintegral_ofReal hi hnneg]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h.le hq).trans (mul_meas_ge_le_integral_of_nonneg hnneg hi q))
  · apply le_trans _ (le_iSup (fun J : RestrictedInstance d D G ↦ ENNReal.ofReal
      (SmallStep.upperQuantile (fullExperiment A J) (fullExcess A J) δ)) I)
    exact ENNReal.ofReal_le_ofReal (AffineMinimax.attainable_quantile P hm hδ.le (by positivity : 0≤2*q)
      (fun ω ↦ (hb ω).2) h)

theorem nonnegative_minimax (hd : 0<d) (hn : 0<n) (hD : 0<D) (hG : 0<G)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8) :
    let m := ⨅ A : FullLearner d n D G,worstExpected (D:=D) (G:=G) A
    let q := ⨅ A : FullLearner d n D G,worstQuantile (D:=D) (G:=G) A δ
    let r := D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))
    ENNReal.ofReal (D*G/(32*Real.sqrt n))≤m ∧ m≤ENNReal.ofReal (D*G/Real.sqrt n) ∧
      ENNReal.ofReal (r/8)≤q ∧ q≤ENNReal.ofReal (36*r) := by
  intro m q r
  have hMean (A : FullLearner d n D G) : ENNReal.ofReal (D*G/(32*Real.sqrt n))≤worstExpected (D:=D) (G:=G) A := by
    apply le_trans _ (restricted_performance hd hn hD hG (δ:=1/8) (by norm_num) le_rfl A).1
    apply ENNReal.ofReal_le_ofReal
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    have hN : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by linarith)
    have h1 : 1/Real.sqrt n≤1 := (div_le_one hN).mpr (Real.one_le_sqrt.mpr hn')
    have hl : 1≤Real.log (1/(1/8:ℝ)) := by
      have hI := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
      have h8 : Real.log (8:ℝ)=3*Real.log 2 := by convert Real.log_pow (2:ℝ) 3 using 1;norm_num
      norm_num at hI
      norm_num
      linarith
    have h2 : 1/Real.sqrt n≤Real.sqrt (Real.log (1/(1/8:ℝ))/n) := by
      rw [Real.sqrt_div (by linarith)]
      exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr hl) hN.le
    have hm := mul_le_mul_of_nonneg_left (le_min h1 h2) (mul_nonneg hD.le hG.le)
    unfold separation
    convert mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ)≤1/32) using 1 <;> ring
  have hQuant (A : FullLearner d n D G) : ENNReal.ofReal (r/8)≤worstQuantile (D:=D) (G:=G) A δ := by
    apply le_trans _ (restricted_performance hd hn hD hG hδ hδ' A).2
    apply ENNReal.ofReal_le_ofReal
    dsimp [r]
    convert mul_le_mul_of_nonneg_left (separation_rate hn hδ hδ') (mul_nonneg hD.le hG.le) using 1
    ring
  let restrict (A : AffineMinimax.FullLearner d n D G) : FullLearner d n D G := fun p ↦ A p.val
  have he (A : AffineMinimax.FullLearner d n D G) :
      worstExpected (D:=D) (G:=G) (restrict A)≤AffineMinimax.worstExpected (D:=D) (G:=G) A := by
    apply iSup_le
    intro I
    exact le_iSup (fun J : Instance d D G ↦ ∫⁻ ω,ENNReal.ofReal (AffineMinimax.fullExcess A J ω)
      ∂AffineMinimax.fullExperiment A J) I.val
  have hq (A : AffineMinimax.FullLearner d n D G) :
      worstQuantile (D:=D) (G:=G) (restrict A) δ≤AffineMinimax.worstQuantile (D:=D) (G:=G) A δ := by
    apply iSup_le
    intro I
    exact le_iSup (fun J : Instance d D G ↦ ENNReal.ofReal (SmallStep.upperQuantile
      (AffineMinimax.fullExperiment A J) (AffineMinimax.fullExcess A J) δ)) I.val
  refine ⟨le_iInf hMean,?_,le_iInf hQuant,?_⟩
  · have heta := div_pos hD (mul_pos hG (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
    let A := MinimaxUpper.averaged (d:=d) (D:=D) MinimaxUpper.unitSeed hn heta hG.le
    exact (iInf_le _ (restrict A)).trans ((he A).trans (MinimaxUpper.expected_upper MinimaxUpper.unitSeed hn hD hG))
  · let A := MinimaxUpper.averaged (d:=d) (D:=D) MinimaxUpper.unitSeed hn
        (MinimaxUpper.pacStep_positive hn hD hG hδ (by linarith)) hG.le
    dsimp [r]
    rw [show 36*(D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n)))=
      36*D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n)) by ring]
    exact (iInf_le _ (restrict A)).trans ((hq A).trans
      (MinimaxUpper.quantile_upper MinimaxUpper.unitSeed hn hD hG hδ (by linarith)))

end LastIterate.Nonnegative
