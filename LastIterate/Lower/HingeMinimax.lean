module

public import LastIterate.Lower.HingeEmbeddings
import all LastIterate.Lower.HingeExperiment
import all LastIterate.Lower.HingeEmbeddings
import Mathlib.Tactic.Positivity

/-! Restricted hinge-only instance and algorithm classes. This is not
a lower bound obtained by inserting a non-hinge loss in a larger class. -/
public section
namespace LastIterate.HingeExperiment
open Set MeasureTheory Metric WorstCase AffineTesting AffineMinimax
open scoped ENNReal RealInnerProductSpace
variable {d n : ℕ} {D G δ : ℝ}

/-- Every bounded-feature binary hinge problem satisfies the sample
regularity and anchor assumptions, beyond the constructed two-point laws. -/
theorem hinge_population {H : Set (Ambient d)} (hH : Convex ℝ H) (x₀ : H)
    (ν : Measure (Datum d G)) [IsProbabilityMeasure ν] :
    PopulationLossOn H ν hinge G := by
  have hm : Measurable (hinge (G:=G) (x₀:Ambient d)) := hinge_measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨hinge_measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd),
    hinge_convex hH,fun x _ y _ z ↦ hinge_lipschitz x y z, x₀,x₀.2,?_⟩
  apply (integrable_const (1+G*‖(x₀:Ambient d)‖)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro z
  have hb := (le_abs_self _).trans (hinge_lipschitz (x₀:Ambient d) 0 z)
  have hz : hinge 0 z = 1 := by simp [hinge]
  have hnn : 0 ≤ hinge (x₀:Ambient d) z := le_max_right .. 
  rw [hz,sub_zero] at hb
  rw [Real.norm_eq_abs,abs_of_nonneg hnn]
  linarith only [hb]

noncomputable abbrev publicInput (H : Set (Ambient d)) (x₀ : H) (G : ℝ) : PublicInput d where
  samples := ⟨Datum d G,inferInstance⟩
  H := H
  loss x := hinge x
  start := x₀

/-- One arbitrary full-sample procedure for each public constrained hinge
problem; knows d,n,D,G, the start and H; never the hidden law. -/
abbrev HingeLearner (d n : ℕ) (_D G : ℝ) :=
  (H : Set (Ambient d)) → (x₀ : H) → FullProcedure (publicInput H x₀ G) n

structure Task (d : ℕ) (D G : ℝ) where
  H : Set (Ambient d)
  start : H
  ν : Measure (Datum d G)
  prob : IsProbabilityMeasure ν
  closed : IsClosed H
  convex : Convex ℝ H
  att : ∃ w ∈ H, IsMinOn (populationRisk ν hinge) H w
  radius : infDist (start : Ambient d) (riskMinimizers H ν hinge) ≤ D

instance (I : Task d D G) : IsProbabilityMeasure I.ν := I.prob

noncomputable abbrev Task.fullInstance (I : Task d D G) : Instance d D G :=
  ⟨⟨⟨Datum d G,inferInstance⟩,I.H,hinge,I.start⟩,I.ν,I.prob,hinge_population I.convex I.start I.ν,
    I.closed,I.convex,I.att,I.radius⟩

noncomputable abbrev Task.P (I : Task d D G) (A : HingeLearner d n D G) :=
  (A I.H I.start).seed.law.prod (Measure.pi fun _ : Fin n ↦ I.ν)
noncomputable abbrev Task.F (I : Task d D G) (A : HingeLearner d n D G)
    (ω : Stream (publicInput I.H I.start G) (A I.H I.start).seed n) :=
  excessRisk I.H I.ν hinge (A I.H I.start |>.output ω).val

noncomputable def minimaxMean (d n : ℕ) (D G : ℝ) : ℝ≥0∞ :=
  ⨅ A : HingeLearner d n D G, ⨆ I : Task d D G, ∫⁻ ω, ENNReal.ofReal (I.F A ω) ∂I.P A
noncomputable def minimaxQuant (d n : ℕ) (D G δ : ℝ) : ℝ≥0∞ :=
  ⨅ A : HingeLearner d n D G, ⨆ I : Task d D G, ENNReal.ofReal (SmallStep.upperQuantile (I.P A) (I.F A) δ)

noncomputable abbrev Witness.task (g : Witness d D G) (r : Bias) (hr : 0<r.val) (s : Bool) : Task d D G :=
  let I := g.instanceOf r hr s
  ⟨g.dom,⟨g.o,g.start⟩,g.μ (sideBias r s),inferInstanceAs (IsProbabilityMeasure (g.μ _)),g.closed,g.convex,
    I.attained,I.within⟩

theorem Witness.minimax (g : Witness d D G) (hn : 0<n) (hδ : 0<δ) (hd : δ≤1/8) :
    ENNReal.ofReal (g.B*g.k/(32*Real.sqrt n)) ≤ minimaxMean d n D G ∧
    ENNReal.ofReal (g.B*g.k*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))/8) ≤ minimaxQuant d n D G δ := by
  constructor
  · apply le_iInf
    intro A
    let a := A g.dom ⟨g.o,g.start⟩
    obtain ⟨s,hs⟩ := (g.rates a hn hδ hd).1
    let r := chosen n (1/8)
    have hr : 0<r.val := separation_pos hn (by norm_num) le_rfl
    let I := g.task r hr s
    apply le_trans _ (le_iSup (fun J : Task d D G ↦ ∫⁻ ω, ENNReal.ofReal (J.F A ω) ∂J.P A) I)
    have hreal : g.B*g.k/(32*Real.sqrt n) ≤ ∫ ω, I.F A ω ∂I.P A := hs
    have h₀ : 0 ≤ᵐ[I.P A] I.F A := ae_of_all _ fun ω ↦ excessRisk_nonneg ((A I.H I.start).output ω).2 I.att
    by_cases hi : Integrable (I.F A) (I.P A)
    · rw [← ofReal_integral_eq_lintegral_ofReal hi h₀]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [integral_undef hi] at hreal
      simp [ENNReal.ofReal_of_nonpos hreal]
  · apply le_iInf
    intro A
    let a := A g.dom ⟨g.o,g.start⟩
    obtain ⟨s,hs⟩ := (g.rates a hn hδ hd).2
    let I := g.task (chosen n δ) (separation_pos hn hδ hd) s
    apply le_trans _ (le_iSup (fun J : Task d D G ↦ ENNReal.ofReal (SmallStep.upperQuantile (J.P A) (J.F A) δ)) I)
    exact ENNReal.ofReal_le_ofReal hs

/-- In any positive dimension if DG≤2, the interval has radius D/2;
the product of that radius and the actual signed slope size is DG/2. -/
theorem sharp_hinge_interval (hdim : 0<d) (hn : 0<n) (hD : 0<D) (hG : 0<G) (hDG : D*G≤2)
    (hδ : 0<δ) (hd : δ≤1/8) :
    ENNReal.ofReal (D*G/(64*Real.sqrt n)) ≤ minimaxMean d n D G ∧
    ENNReal.ofReal (D*G*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))/16) ≤ minimaxQuant d n D G δ := by
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hdim
  have h := (intervalWitness e he hD hG hDG).minimax hn hδ hd
  convert h using 3 <;> dsimp [intervalWitness] <;> ring

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
theorem sharp_hinge_plane (hdim : 2≤d) (hn : 0<n) (hD : 0<D) (hG : 0<G) (hδ : 0<δ) (hd : δ≤1/8) :
    ENNReal.ofReal (D*(G/Real.sqrt 2)/(32*Real.sqrt n)) ≤ minimaxMean d n D G ∧
    ENNReal.ofReal (D*(G/Real.sqrt 2)*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))/8) ≤ minimaxQuant d n D G δ := by
  obtain ⟨e,f,he,hf,hef⟩ := two_directions hdim
  exact (planeWitness e f he hf hef hD hG).minimax hn hδ hd

end LastIterate.HingeExperiment
