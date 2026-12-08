module

public import LastIterate.Lower.MinimaxUpper
public import LastIterate.RestrictedAverage
import all LastIterate.Lower.AffineMinimax
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.SmallStep
import all LastIterate.Lower.PublicProx

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/

public section
namespace LastIterate.MinimaxRestricted
open Set MeasureTheory WorstCase AffineMinimax MinimaxUpper Metric
open scoped ENNReal
variable {d n : ℕ} {D G : ℝ}

noncomputable abbrev ballDomain (p : PublicInput d) (D : ℝ) := p.H ∩ closedBall (p.start : Ambient d) D

noncomputable abbrev ballPublic (p : PublicInput d) (D : ℝ) (hD : 0 ≤ D) : PublicInput d where
  samples := p.samples
  H := ballDomain p D
  loss x := p.loss ⟨x.val,x.2.1⟩
  start := ⟨p.start,p.start.2,mem_closedBall_self hD⟩

noncomputable abbrev ballProblem (p : Problem d) (D : ℝ) (hD : 0 ≤ D) : Problem d where
  samples := p.samples
  H := ballDomain p.publicInput D
  loss := p.loss
  start := (ballPublic p.publicInput D hD).start

theorem ball_preserves_optimum (I : Instance d D G) (hG : 0≤G) :
    let p := I.publicProblem
    let K := ballDomain p.publicInput D
    optimalRisk K I.μ p.loss = optimalRisk p.H I.μ p.loss ∧
    (∃ u ∈ K, IsMinOn (populationRisk I.μ p.loss) K u) ∧
    infDist (p.start : Ambient d) (riskMinimizers K I.μ p.loss) ≤ D := by
  let p := I.publicProblem
  let K := ballDomain p.publicInput D
  obtain ⟨u,hu,hd⟩ := I.data.exists_minimizer_dist_le hG I.closed I.attained I.within
  have hdu : dist (p.start : Ambient d) u ≤ D := by rwa [dist_eq_norm]
  have hk : u ∈ K := ⟨hu.1,by rw [mem_closedBall,dist_comm]; exact hdu⟩
  have hmin : IsMinOn (populationRisk I.μ p.loss) K u := isMinOn_iff.mpr fun w hw ↦ by
    rw [show populationRisk I.μ p.loss u = optimalRisk p.H I.μ p.loss from hu.2]
    exact sub_nonneg.mp (excessRisk_nonneg hw.1 I.attained)
  have hopt := optimalRisk_eq_of_min hk hmin
  have hmem : u ∈ riskMinimizers K I.μ p.loss := ⟨hk,hopt.symm⟩
  exact ⟨hopt.trans hu.2,⟨u,hk,hmin⟩,(infDist_le_dist_of_mem hmem).trans hdu⟩

noncomputable abbrev ballInstance (I : Instance d D G) (hD : 0 ≤ D) (hG : 0 ≤ G) : Instance d D G :=
  let p := ballProblem I.publicProblem D hD
  let hc := I.convex.inter (convex_closedBall (I.publicProblem.start : Ambient d) D)
  ⟨p,I.μ,I.probability,I.data.restrict_convex inter_subset_left hc ⟨p.start,p.start.2⟩,
    I.closed.inter isClosed_closedBall,hc,(ball_preserves_optimum I hG).2.1,(ball_preserves_optimum I hG).2.2⟩

/-- This full learner takes no confidence parameter. Its averaged sample
proximal output on the smaller public problem is feasible on the original. -/
noncomputable abbrev learner (s : Seed) (hn : 0<n) (hD : 0<D) (hG : 0<G) :
    FullLearner d n D G := fun p ↦
  let q := ballPublic p D hD.le
  let hη := div_pos hD (mul_pos hG (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
  let a := averaged (D:=D) s hn hη hG.le q
  { seed := a.seed
    output := fun ω ↦ ⟨(a.output ω : Ambient d),(a.output ω).2.1⟩
    measurable := (measurable_subtype_coe.comp a.measurable).subtype_mk }

theorem single_learner (s : Seed) (hn : 0<n) (hD : 0<D) (hG : 0<G) :
    let A := learner (d:=d) s hn hD hG
    worstExpected (D:=D) (G:=G) A ≤ ENNReal.ofReal (D*G/Real.sqrt n) ∧
    ∀ δ : ℝ, 0<δ → δ≤1 → worstQuantile (D:=D) (G:=G) A δ ≤
      ENNReal.ofReal (4*D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))) := by
  let A := learner (d:=d) s hn hD hG
  let η := D/(G*Real.sqrt n)
  have hη : 0 < η := div_pos hD (mul_pos hG (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
  let B := averaged (d:=d) (D:=D) s hn hη hG.le
  let R := PublicProx.learner (d:=d) (D:=D) s hn hη hG.le
  have hperf (I : Instance d D G) (ω : Stream I.publicProblem.publicInput s n) :
      fullExcess A I ω = fullExcess B (ballInstance I hD.le hG.le) ω := by
    change _ - _ = _ - _
    rw [(ball_preserves_optimum I hG.le).1]
  constructor
  · change (⨆ I : Instance d D G, ∫⁻ ω, ENNReal.ofReal (fullExcess A I ω) ∂fullExperiment A I) ≤ _
    apply iSup_le
    intro I
    let J := ballInstance I hD.le hG.le
    have he := le_iSup (fun J : Instance d D G ↦ ∫⁻ ω, ENNReal.ofReal (fullExcess B J ω) ∂fullExperiment B J) J
    simpa only [hperf] using he.trans (expected_upper (d:=d) s hn hD hG)
  · intro δ hδ hd
    change (⨆ I : Instance d D G, ENNReal.ofReal (SmallStep.upperQuantile (fullExperiment A I) (fullExcess A I) δ)) ≤ _
    apply iSup_le
    intro I
    let p := I.publicProblem
    let J := ballInstance I hD.le hG.le
    have run := finite_sample_run (PublicProx.learner_admissible s hn hη hG.le) J
    unfold experiment at run
    have hp := I.data.average_confidence_independent hn hD hG I.closed I.convex p.start I.attained I.within
      (R J.publicProblem).path run
    have he (ω : Stream p.publicInput s n) : fullExcess A I ω =
        excessRisk p.H I.μ p.loss (iterateAverage n (fun i ↦ ((R J.publicProblem).path i ω : Ambient d))) :=
      congrArg (excessRisk p.H I.μ p.loss) (average_output_val J.publicProblem.publicInput (R J.publicProblem) hn J.convex ω)
    apply ENNReal.ofReal_le_ofReal
    unfold SmallStep.upperQuantile
    apply csInf_le
    · exact ⟨0,fun _ h ↦ h.1⟩
    refine ⟨mul_nonneg (by positivity) (le_min zero_le_one (Real.sqrt_nonneg _)),?_⟩
    simpa only [he] using hp.2 δ hδ hd

end LastIterate.MinimaxRestricted
