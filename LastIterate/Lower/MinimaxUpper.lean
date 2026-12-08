module

public import LastIterate.Lower.PublicProx
public import LastIterate.Lower.AffineMinimax
public import LastIterate.AverageTuning
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.AffineMinimax
import all LastIterate.Lower.SmallStep
import all LastIterate.Lower.PublicProx
import all LastIterate.Averages

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/

public section
namespace LastIterate.MinimaxUpper
open Set MeasureTheory WorstCase AffineMinimax
open scoped ENNReal
variable {d n : ℕ} {D G η δ : ℝ}

noncomputable def unitSeed : Seed := ⟨⟨Unit,inferInstance⟩,Measure.dirac (),inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))⟩

theorem measurable_path_public (p : PublicInput d) (a : Procedure p n) {i : ℕ} (hi : i ≤ n) :
    Measurable (a.path i) := by
  have hs : (seedInfo p a.seed n).field ≤ (inferInstance : MeasurableSpace (Stream p a.seed n)) := measurable_iff_comap_le.mp
    (measurable_fst : Measurable (Prod.fst : Stream p a.seed n → _))
  have hm (j : Fin n) : Measurable (coord p a.seed j) := (measurable_pi_apply j).comp measurable_snd
  exact (a.adapted i hi).mono (sampleHistory_le hs (fun j ↦ measurable_iff_comap_le.mp (hm j)) i) le_rfl

noncomputable def averageOutput (p : PublicInput d) (a : Procedure p n) (hn : 0<n) :
    Stream p a.seed n → p.H := by
  classical
  exact if h : Convex ℝ p.H then fun ω ↦
    ⟨iterateAverage n (fun i ↦ (a.path i ω : Ambient d)),iterateAverage_mem h hn (fun i _ ↦ (a.path i ω).2)⟩
    else fun _ ↦ p.start

theorem average_output_val (p : PublicInput d) (a : Procedure p n) (hn : 0<n)
    (hc : Convex ℝ p.H) (ω : Stream p a.seed n) :
    (averageOutput p a hn ω : Ambient d) = iterateAverage n (fun i ↦ (a.path i ω : Ambient d)) := by
  simp [averageOutput,hc]

theorem average_output_measurable (p : PublicInput d) (a : Procedure p n) (hn : 0<n) :
    Measurable (averageOutput p a hn) := by
  classical
  by_cases h : Convex ℝ p.H
  · simp only [averageOutput,h,↓reduceDIte]
    apply Measurable.subtype_mk
    exact ((Finset.range n).measurable_fun_sum (fun i hi ↦ measurable_subtype_coe.comp
      (measurable_path_public p a (Finset.mem_range.mp hi).le))).const_smul (n:ℝ)⁻¹
  · simp only [averageOutput,h,↓reduceDIte]; exact measurable_const

noncomputable abbrev averaged {η : ℝ} (s : Seed) (hn : 0 < n) (hη : 0 < η) (hG : 0 ≤ G) :
    FullLearner d n D G := fun p ↦
  let a := PublicProx.learner (d:=d) (D:=D) s hn hη hG p
  ⟨a.seed,averageOutput p a hn,average_output_measurable p a hn⟩

theorem actual_average (s : Seed) (hn : 0 < n) (hη : 0 < η) (hG : 0 ≤ G) (I : Instance d D G)
    (ω : Stream I.publicProblem.publicInput s n) :
    fullExcess (averaged s hn hη hG) I ω =
      excessRisk I.publicProblem.H I.μ I.publicProblem.loss (iterateAverage n (fun i ↦
        ((PublicProx.learner (d:=d) (D:=D) s hn hη hG I.publicProblem.publicInput).path i ω : Ambient d))) :=
  congrArg (excessRisk I.publicProblem.H I.μ I.publicProblem.loss)
    (average_output_val I.publicProblem.publicInput (PublicProx.learner (D:=D) s hn hη hG I.publicProblem.publicInput)
      hn I.convex ω)

theorem expected_upper (s : Seed) (hn : 0<n) (hD : 0<D) (hG : 0<G) :
    let heta := div_pos hD (mul_pos hG (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
    worstExpected (d:=d) (D:=D) (G:=G) (averaged s hn heta hG.le) ≤ ENNReal.ofReal (D*G/Real.sqrt n) := by
  let η := D/(G*Real.sqrt n)
  have heta : 0 < η := div_pos hD (mul_pos hG (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
  let R := PublicProx.learner (d:=d) (D:=D) s hn heta hG.le
  let A := averaged (d:=d) (D:=D) s hn heta hG.le
  change (⨆ I : Instance d D G, ∫⁻ ω, ENNReal.ofReal (fullExcess A I ω) ∂fullExperiment A I) ≤ _
  apply iSup_le
  intro I
  have run := finite_sample_run (D:=D) (PublicProx.learner_admissible s hn heta hG.le) I
  unfold experiment at run
  have hcap := I.data.average_cap run hn heta.le hG.le I.closed I.convex I.attained I.within
  have he := I.data.expected_average_tuned run hn hD hG I.closed I.convex I.attained I.within
  let f := fullExcess A I
  have hf : Measurable f := ((I.data.lipschitzOnWith hG.le).continuousOn.domRestrict.measurable.comp
    (A I.publicProblem).measurable).sub measurable_const
  have h₀ : 0 ≤ᵐ[fullExperiment A I] f := ae_of_all _ fun ω ↦
    excessRisk_nonneg ((A I.publicProblem).output ω).2 I.attained
  have hbound : ∀ᵐ ω ∂fullExperiment A I, f ω ≤ D*G+n*η*G^2 := by
    simpa only [f,A,actual_average,fullExperiment] using hcap
  have hi : Integrable f (fullExperiment A I) := by
    apply (integrable_const (D*G+n*η*G^2)).mono' hf.aestronglyMeasurable
    filter_upwards [h₀,hbound] with ω hl hu
    simpa only [Real.norm_eq_abs,abs_of_nonneg hl] using hu
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀]
  apply ENNReal.ofReal_le_ofReal
  simpa only [f,A,actual_average,fullExperiment] using he

theorem pacStep_positive (hn : 0<n) (hD : 0<D) (hG : 0<G) (hδ : 0<δ) (hd : δ≤1) :
    0 < D/(G*Real.sqrt (n*Real.log (Real.exp 1/δ))) := by
  have hlog : 0 < Real.log (Real.exp 1/δ) := by
    rw [Real.log_div (Real.exp_ne_zero _) hδ.ne',Real.log_exp]
    linarith only [Real.log_nonpos hδ.le hd]
  exact div_pos hD (mul_pos hG (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hlog)))

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
theorem extreme_cap (s : Seed) (hn : 0<n) (hD : 0<D) (hG : 0<G) (hδ : 0<δ) (hd : δ≤1)
    (hbig : (n:ℝ) ≤ Real.log (Real.exp 1/δ)) (I : Instance d D G) :
    let A := averaged (d:=d) (D:=D) s hn (pacStep_positive hn hD hG hδ hd) hG.le
    ∀ᵐ ω ∂fullExperiment A I, fullExcess A I ω ≤ 2*D*G := by
  let L := Real.log (Real.exp 1/δ)
  let η := D/(G*Real.sqrt (n*L))
  let heta := pacStep_positive hn hD hG hδ hd
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : (n:ℝ) ≤ Real.sqrt (n*L) := Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left hbig hn'.le])
  have hpos := hn'.trans_le hr
  have he : n*η*G^2 = D*G*(n/Real.sqrt (n*L)) := by dsimp [η]; field_simp
  have hd' : n*η*G^2 ≤ D*G := by
    rw [he]; exact mul_le_of_le_one_right (mul_nonneg hD.le hG.le) ((div_le_one hpos).mpr hr)
  have run := finite_sample_run (PublicProx.learner_admissible s hn heta hG.le) I
  unfold experiment at run
  have hc := I.data.average_cap run hn heta.le hG.le I.closed I.convex I.attained I.within
  have hres := hc.mono (fun ω h ↦ h.trans (show D*G+n*η*G^2 ≤ 2*D*G by linarith only [hd']))
  simpa only [actual_average,fullExperiment] using hres

theorem quantile_upper (s : Seed) (hn : 0<n) (hD : 0<D) (hG : 0<G) (hδ : 0<δ) (hd : δ≤1) :
    worstQuantile (d:=d) (D:=D) (G:=G) (averaged s hn (pacStep_positive hn hD hG hδ hd) hG.le) δ ≤
      ENNReal.ofReal (36*D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))) := by
  let heta := pacStep_positive hn hD hG hδ hd
  let A := averaged (d:=d) (D:=D) s hn heta hG.le
  change (⨆ I : Instance d D G, ENNReal.ofReal (SmallStep.upperQuantile (fullExperiment A I) (fullExcess A I) δ)) ≤ _
  apply iSup_le
  intro I
  apply ENNReal.ofReal_le_ofReal
  unfold SmallStep.upperQuantile
  apply csInf_le
  · exact ⟨0,fun _ h ↦ h.1⟩
  have run := finite_sample_run (PublicProx.learner_admissible s hn heta hG.le) I
  unfold experiment at run
  have hp := I.data.average_pac_tuned run hn hD hG I.closed I.convex I.attained I.within hδ hd
  refine ⟨mul_nonneg (by positivity) (le_min zero_le_one (Real.sqrt_nonneg _)),?_⟩
  simpa only [A,actual_average,fullExperiment] using hp

/-- The two-sided unrestricted minimax statements, with the exact same
learner and instance classes for upper and lower. PAC optimization at each
prescribed confidence may select a different stepsize. -/
theorem minimax_all (hd : 0<d) (hn : 0<n) (hD : 0<D) (hG : 0<G) (hδ : 0<δ) (hδ' : δ≤1/8) :
    let mean := ⨅ A : FullLearner d n D G, worstExpected (D:=D) (G:=G) A
    let quant := ⨅ A : FullLearner d n D G, worstQuantile (D:=D) (G:=G) A δ
    let rate := D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))
    ENNReal.ofReal (D*G/(32*Real.sqrt n)) ≤ mean ∧ mean ≤ ENNReal.ofReal (D*G/Real.sqrt n) ∧
      ENNReal.ofReal (rate/8) ≤ quant ∧ quant ≤ ENNReal.ofReal (36*rate) := by
  have hlow := sharp_affine hd hn hD hG hδ hδ'
  refine ⟨hlow.1,?_,hlow.2,?_⟩
  · exact (iInf_le _ _).trans (expected_upper (d:=d) unitSeed hn hD hG)
  · rw [show 36*(D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))) =
      36*D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n)) by ring]
    exact (iInf_le _ _).trans (quantile_upper (d:=d) unitSeed hn hD hG hδ (by linarith))

end LastIterate.MinimaxUpper
