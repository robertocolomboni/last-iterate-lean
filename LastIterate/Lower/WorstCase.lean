module

public import LastIterate.Lower.SmallStep
import all LastIterate.Lower.SmallStep
public import LastIterate.AverageExpectation
import Mathlib.Tactic.Positivity

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/

public section
namespace LastIterate.WorstCase
open Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

instance (d : ℕ) : MeasurableSpace (Ambient d) := borel _
instance (d : ℕ) : BorelSpace (Ambient d) := ⟨rfl⟩

/-- Any small measurable space; no countability or standard-Borel assumption. -/
structure Space where
  carrier : Type
  field : MeasurableSpace carrier

instance (s : Space) : MeasurableSpace s.carrier := s.field

structure Seed where
  space : Space
  law : Measure space.carrier
  probability : IsProbabilityMeasure law

instance (s : Seed) : IsProbabilityMeasure s.law := s.probability

/-- Ambient representation used by the project integral library. Its
off-domain extension is never passed to the learner. -/
structure Problem (d : ℕ) where
  samples : Space
  H : Set (Ambient d)
  loss : Ambient d → samples.carrier → ℝ
  start : H

/-- Exactly the public inputs on which the fixed procedure can depend.
Even the sample loss is visible only on H. The values D,G, eta and n are
fixed for the whole learner family. -/
structure PublicInput (d : ℕ) where
  samples : Space
  H : Set (Ambient d)
  loss : H → samples.carrier → ℝ
  start : H

abbrev Problem.publicInput {d : ℕ} (p : Problem d) : PublicInput d where
  samples := p.samples
  H := p.H
  loss v := p.loss v
  start := p.start

instance {d : ℕ} : Coe (Problem d) (PublicInput d) := ⟨Problem.publicInput⟩

theorem identical_public_input {d : ℕ} (Z : Space) (H : Set (Ambient d)) (x : H)
    (f g : Ambient d → Z.carrier → ℝ) (he : ∀ v ∈ H, ∀ z, f v z = g v z) :
    (Problem.mk Z H f x).publicInput = (Problem.mk Z H g x).publicInput := by
  have h : (fun v : H ↦ f v) = (fun v : H ↦ g v) := funext fun v ↦ funext (he v v.2)
  unfold Problem.publicInput
  congr 1

/-- An actual instance adds the hidden law and the manuscript's assumptions.
This object is NOT passed to the learner. -/
structure Instance (d : ℕ) (D G : ℝ) where
  publicProblem : Problem d
  μ : Measure publicProblem.samples.carrier
  probability : IsProbabilityMeasure μ
  data : PopulationLossOn publicProblem.H μ publicProblem.loss G
  closed : IsClosed publicProblem.H
  convex : Convex ℝ publicProblem.H
  attained : ∃ u ∈ publicProblem.H, IsMinOn (populationRisk μ publicProblem.loss) publicProblem.H u
  within : Metric.infDist (publicProblem.start : Ambient d) (riskMinimizers publicProblem.H μ publicProblem.loss) ≤ D

instance {d : ℕ} {D G : ℝ} (I : Instance d D G) : IsProbabilityMeasure I.μ := I.probability

abbrev Stream {d : ℕ} (p : PublicInput d) (s : Seed) (n : ℕ) :=
  s.space.carrier × (Fin n → p.samples.carrier)

def seedInfo {d : ℕ} (p : PublicInput d) (s : Seed) (n : ℕ) : InitialInformation (Stream p s n) :=
  ⟨s.space.field.comap Prod.fst⟩

def coord {d : ℕ} (p : PublicInput d) (s : Seed) {n : ℕ} (j : Fin n) (ω : Stream p s n) := ω.2 j

def observation {d : ℕ} (p : PublicInput d) (s : Seed) {n : ℕ} (hn : 0 < n)
    (t : ℕ) : Stream p s n → p.samples.carrier :=
  coord p s (if ht : t < n then ⟨t,ht⟩ else ⟨0,hn⟩)

theorem observation_fin {d n : ℕ} (p : PublicInput d) (s : Seed) (hn : 0<n) (j : Fin n) :
    observation p s hn j.val = coord p s j := by simp [observation,j.isLt]

/-- One procedure at one public problem: neither path nor seed law is given
the sampling distribution. Prefix measurability is the original filtration,
not measurability relative to the whole product sample. -/
structure Procedure {d : ℕ} (p : PublicInput d) (n : ℕ) where
  seed : Seed
  path : ℕ → Stream p seed n → p.H
  adapted : ∀ t ≤ n, Measurable[sampleHistory (seedInfo p seed n).field
    (fun j : Fin n ↦ p.samples.field.comap (coord p seed j)) t] (path t)

/-- Fixed measurable learner over ALL public problems. In particular the same
`A p` is used for every law on p, even when a nontrivial seed is used. -/
abbrev Learner (d n : ℕ) (_D _G _η : ℝ) := (p : PublicInput d) → Procedure p n

noncomputable def experiment {d n : ℕ} {D G η : ℝ} (A : Learner d n D G η) (I : Instance d D G) :
    Measure (Stream I.publicProblem.publicInput (A I.publicProblem).seed n) :=
  (A I.publicProblem).seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.μ))

instance experiment_prob {d n : ℕ} {D G η : ℝ} (A : Learner d n D G η) (I : Instance d D G) :
    IsProbabilityMeasure (experiment (η := η) A I) := by unfold experiment; infer_instance

/-- Statistical and filtration facts of the canonical seeded experiment,
regardless of whether the algorithm is admissible. -/
theorem sampling {d n : ℕ} {D G η : ℝ} (A : Learner d n D G η) (I : Instance d D G) :
    let p := I.publicProblem
    let s := (A p).seed
    let P := experiment (η := η) A I
    (∀ j : Fin n, Measurable (coord p.publicInput s j)) ∧
      (∀ j : Fin n, P.map (coord p.publicInput s j) = I.μ) ∧
      iIndepFun (coord p.publicInput s (n:=n)) P ∧
      Indep (seedInfo p.publicInput s n).field (⨆ j : Fin n, p.samples.field.comap (coord p.publicInput s j)) P := by
  let p := I.publicProblem
  let s := (A p).seed
  let μs := Measure.pi (fun _ : Fin n ↦ I.μ)
  have hm (j : Fin n) : Measurable (coord p.publicInput s j) := (measurable_pi_apply j).comp measurable_snd
  have hl (j : Fin n) : (s.law.prod μs).map (coord p.publicInput s j) = I.μ :=
    ((measurePreserving_eval (fun _ : Fin n ↦ I.μ) j).comp (measurePreserving_snd (μ := s.law) (ν := μs))).map_eq
  refine ⟨hm,hl,?_,?_⟩
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hm j).aemeasurable)).mpr
    change (s.law.prod μs).map Prod.snd = Measure.pi (fun j : Fin n ↦ (s.law.prod μs).map (coord p.publicInput s j))
    simp_rw [hl]
    exact (measurePreserving_snd (μ := s.law) (ν := μs)).map_eq
  · have hfull : Indep (s.space.field.comap (Prod.fst : Stream p.publicInput s n → _))
          ((inferInstance : MeasurableSpace (Fin n → p.samples.carrier)).comap Prod.snd)
          (s.law.prod μs) :=
        indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    apply indep_of_indep_of_le hfull le_rfl
    apply iSup_le
    intro j
    exact measurable_iff_comap_le.mp ((measurable_pi_apply j).comp (measurable_iff_comap_le.mpr le_rfl))

def Admissible {d n : ℕ} {D G η : ℝ} (hn : 0 < n) (A : Learner d n D G η) : Prop :=
  ∀ I : Instance d D G,
    let p := I.publicProblem
    let a := A p
    let P := experiment (η := η) A I
    (∀ᵐ ω ∂P, a.path 0 ω = p.start) ∧
    (∀ᵐ ω ∂P, HasSteps p.H (fun i ↦ (a.path i ω : Ambient d))
      (fun i v ↦ p.loss v (observation p.publicInput a.seed hn i ω)) η G n)

theorem finite_sample_run {d n : ℕ} {D G η : ℝ} {hn : 0 < n} {A : Learner d n D G η}
    (hA : Admissible (D:=D) (G:=G) (η:=η) hn A) (I : Instance d D G) :
    let p := I.publicProblem
    let a := A p
    FiniteSampleRun (experiment (η:=η) A I) I.μ p.H p.loss η G n p.start
      (seedInfo p.publicInput a.seed n) a.path (observation p.publicInput a.seed hn) := by
  let p := I.publicProblem
  let a := A p
  obtain ⟨hm,hl,hi,hseed⟩ := sampling (η:=η) A I
  have hfields : (fun i : Fin n ↦ (inferInstance : MeasurableSpace p.samples.carrier).comap
        (observation p.publicInput a.seed hn i.val)) = (fun i : Fin n ↦ p.samples.field.comap (coord p.publicInput a.seed i)) := by
    funext i
    rw [observation_fin]
    rfl
  refine ⟨measurable_iff_comap_le.mp measurable_fst, ?_, ?_, ?_, ?_, (hA I).1, ?_, (hA I).2⟩
  · simpa only [observation_fin] using hm
  · simpa only [observation_fin] using hi
  · simpa only [observation_fin] using hl
  · change Indep _ (iSup (fun i : Fin n ↦ (inferInstance : MeasurableSpace p.samples.carrier).comap
      (observation p.publicInput a.seed hn i.val))) _
    rw [hfields]
    exact hseed
  · intro t ht
    change Measurable[sampleHistory _ (fun i : Fin n ↦ (inferInstance : MeasurableSpace p.samples.carrier).comap
      (observation p.publicInput a.seed hn i.val)) t] (a.path t)
    rw [hfields]
    exact a.adapted t ht

noncomputable def perf {d n : ℕ} {D G η : ℝ} (A : Learner d n D G η) (I : Instance d D G)
    (ω : Stream I.publicProblem.publicInput (A I.publicProblem).seed n) :=
  excessRisk I.publicProblem.H I.μ I.publicProblem.loss ((A I.publicProblem).path n ω)

noncomputable def mean {d n : ℕ} {D G η : ℝ} (A : Learner d n D G η) (I : Instance d D G) :=
  ∫ ω, perf (η:=η) A I ω ∂experiment (η:=η) A I

noncomputable def quant {d n : ℕ} {D G η : ℝ} (A : Learner d n D G η) (δ : ℝ) (I : Instance d D G) :=
  SmallStep.upperQuantile (experiment (η:=η) A I) (perf (η:=η) A I) δ

noncomputable def worstMean {d n : ℕ} {D G η : ℝ} (A : Learner d n D G η) :=
  sSup (range (mean (D:=D) (G:=G) (η:=η) A))
noncomputable def worstQuant {d n : ℕ} {D G η : ℝ} (A : Learner d n D G η) (δ : ℝ) :=
  sSup (range (quant (D:=D) (G:=G) (η:=η) A δ))

theorem deterministic_cap {d n : ℕ} {D G η : ℝ} {A : Learner d n D G η} {hn : 0 < n}
    (hA : Admissible (D:=D) (G:=G) (η:=η) hn A) (hη : 0 ≤ η) (hG : 0 ≤ G) (I : Instance d D G) :
    ∀ᵐ ω ∂experiment (η:=η) A I, 0 ≤ perf (η:=η) A I ω ∧ perf (η:=η) A I ω ≤ D*G+n*η*G^2 := by
  obtain ⟨hi,hs⟩ := hA I
  filter_upwards [hi,hs] with ω hinit hsteps
  refine ⟨excessRisk_nonneg ((A I.publicProblem).path n ω).2 I.attained, ?_⟩
  exact hsteps.population_excess_cap I.data hη hG (fun i _ ↦ ((A I.publicProblem).path i ω).2)
    I.closed I.attained (by rw [hinit]; exact I.within) le_rfl

theorem prob_measurable {d n : ℕ} {D G η : ℝ} {A : Learner d n D G η} {hn : 0 < n}
    (hA : Admissible (D:=D) (G:=G) (η:=η) hn A) (hG : 0 ≤ G) (I : Instance d D G) :
    Measurable (perf (η:=η) A I) := by
  let p := I.publicProblem
  let a := A p
  have hr := finite_sample_run hA I
  have had := hr.adapted n le_rfl
  have hle := sampleHistory_le hr.seed_le (fun i ↦ measurable_iff_comap_le.mp (hr.observed i)) n
  have hh : Measurable (a.path n) := had.mono hle le_rfl
  exact ((I.data.lipschitzOnWith hG).continuousOn.domRestrict.measurable.comp hh).sub measurable_const

theorem bounded_performance {d n : ℕ} {D G η δ : ℝ} {A : Learner d n D G η} {hn : 0 < n}
    (hA : Admissible (D:=D) (G:=G) (η:=η) hn A) (hη : 0 ≤ η) (hG : 0 ≤ G) (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    BddAbove (range (mean (D:=D) (G:=G) (η:=η) A)) ∧
    BddAbove (range (quant (D:=D) (G:=G) (η:=η) A δ)) := by
  let B := D*G+n*η*G^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  constructor
  · refine ⟨B, ?_⟩
    rintro _ ⟨I,rfl⟩
    have hb := deterministic_cap hA hη hG I
    have hi : Integrable (perf (η:=η) A I) (experiment (η:=η) A I) := by
      apply (integrable_const B).mono' (prob_measurable hA hG I).aestronglyMeasurable
      filter_upwards [hb] with ω hw
      simpa only [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2
    simpa [mean] using (integral_mono_ae hi (integrable_const B) (hb.mono fun _ h ↦ h.2))
  · refine ⟨B, ?_⟩
    rintro _ ⟨I,rfl⟩
    unfold quant SmallStep.upperQuantile
    apply csInf_le
    · exact ⟨0,fun _ h ↦ h.1⟩
    refine ⟨hB, ?_⟩
    have he : {ω | perf (η:=η) A I ω ≤ B} =ᵐ[experiment (η:=η) A I] univ := by
      filter_upwards [deterministic_cap hA hη hG I] with ω hw
      simp [show perf (η:=η) A I ω ≤ B from hw.2]
    rw [measureReal_congr he,probReal_univ]
    linarith

section Witnesses
variable {d n : ℕ} {D G η : ℝ}

noncomputable def lineProblem {Z : Type} [mZ : MeasurableSpace Z] (e : Ambient d) (loss : ℝ → Z → ℝ)
    (x₀ : ℝ) (hx : 0 ≤ x₀) : Problem d where
  samples := ⟨Z,mZ⟩
  H := SmallStep.lineRay e
  loss w := loss ⟪e,w⟫
  start := ⟨x₀ • e, x₀, hx, rfl⟩

/-- Genuine class membership for any of the embedded scalar witnesses.
The initial-distance predicate concerns the full actual minimizing set. -/
noncomputable def lineInstance {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (loss : ℝ → Z → ℝ) (e : Ambient d) (he : ‖e‖ = 1) (x₀ : ℝ) (hx : 0 ≤ x₀) (hD : x₀ ≤ D)
    (hp : PopulationLossOn SmallStep.ray μ loss G)
    (hmin : IsMinOn (populationRisk μ loss) SmallStep.ray 0) : Instance d D G := by
  let p := lineProblem e loss x₀ hx
  obtain ⟨hm,h₀,hd⟩ := SmallStep.line_minimum μ loss he hmin hx
  obtain ⟨_,hc,hv⟩ := SmallStep.line_domain he
  refine ⟨p, μ, inferInstanceAs (IsProbabilityMeasure μ), SmallStep.line_learning_problem he hp,
    hc, hv, ⟨0,h₀,hm⟩, ?_⟩
  change Metric.infDist (x₀ • e) (riskMinimizers (SmallStep.lineRay e) μ (fun w ↦ loss ⟪e,w⟫)) ≤ D
  have hmem : (0 : Ambient d) ∈ riskMinimizers (SmallStep.lineRay e) μ (fun w ↦ loss ⟪e,w⟫) :=
    ⟨h₀, (optimalRisk_eq_of_min h₀ hm).symm⟩
  exact (Metric.infDist_le_dist_of_mem hmem).trans (by rw [dist_eq_norm,hd]; exact hD)

noncomputable def slowInstance (e : Ambient d) (he : ‖e‖ = 1) (n : ℕ) (D G η : ℝ)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hη : 0 ≤ η) : Instance d D G :=
  lineInstance SmallStep.slowLaw (SmallStep.slowLoss (SmallStep.slowSlope n D G η)) e he D hD le_rfl
    (SmallStep.slow_learning_problem hG hD hη) (SmallStep.slow_minimum (le_min hG (by positivity)))

noncomputable def coinInstance (e : Ambient d) (he : ‖e‖ = 1) (D G : ℝ)
    (hD : 0 ≤ D) (hG : 0 ≤ G) : Instance d D G :=
  lineInstance SmallStep.coin (SmallStep.signedLoss G) e he 0 le_rfl hD
    (SmallStep.coin_learning_problem hG) (SmallStep.coin_minimum hG)

theorem measurable_path {A : Learner d n D G η} {hn : 0 < n}
    (hA : Admissible (D:=D) (G:=G) (η:=η) hn A) (I : Instance d D G) {t : ℕ} (ht : t ≤ n) :
    Measurable ((A I.publicProblem).path t) := by
  have hr := finite_sample_run hA I
  exact (hr.adapted t ht).mono (sampleHistory_le hr.seed_le
    (fun i ↦ measurable_iff_comap_le.mp (hr.observed i)) t) le_rfl

/-- The manuscript theorem over the actual class (623), the same public-input
learner (625), and its worst mean and worst upper quantile (628–634).
There is no witness-membership premise or finiteness-of-supremum premise. -/
theorem sharp_small {δ : ℝ} (hd : 0 < d) (hn : 0 < n) (hD : 0 < D)
    (hG : 0 < G) (hη : 0 < η) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    {A : Learner d n D G η} (hA : Admissible (D:=D) (G:=G) (η:=η) hn A) :
    (min (D*G) (D^2/(n*η)) + η*G^2)/16 ≤ worstMean (D:=D) (G:=G) (η:=η) A ∧
    (min (D*G) (D^2/(n*η)) + η*G^2*min (n:ℝ) (Real.log (Real.exp 1/δ)))/40 ≤
      worstQuant (D:=D) (G:=G) (η:=η) A δ := by
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hd
  let I₀ := slowInstance e he n D G η hD.le hG.le hη.le
  let I₁ := coinInstance e he D G hD.le hG.le
  let z := observation I₁.publicProblem.publicInput (A I₁.publicProblem).seed hn
  let r₀ : SmallStep.EmbeddedRun (experiment (η:=η) A I₀) e
      (fun _ _ v ↦ SmallStep.slowSlope n D G η*v) D η G n := {
    W := fun t ω ↦ ((A I₀.publicProblem).path t ω : Ambient d)
    terminal_measurable := measurable_subtype_coe.comp (measurable_path hA I₀ le_rfl)
    initial := (hA I₀).1.mono (fun _ hh ↦ congrArg Subtype.val hh)
    feasible := ae_of_all _ (fun ω i _ ↦ ((A I₀.publicProblem).path i ω).2)
    steps := (hA I₀).2 }
  let r₁ : SmallStep.EmbeddedRun (experiment (η:=η) A I₁) e
      (fun i ω v ↦ SmallStep.signedLoss G v (z i ω)) 0 η G n := {
    W := fun t ω ↦ ((A I₁.publicProblem).path t ω : Ambient d)
    terminal_measurable := measurable_subtype_coe.comp (measurable_path hA I₁ le_rfl)
    initial := (hA I₁).1.mono (fun _ hh ↦ congrArg Subtype.val hh)
    feasible := ae_of_all _ (fun ω i _ ↦ ((A I₁.publicProblem).path i ω).2)
    steps := (hA I₁).2 }
  have hsam := finite_sample_run hA I₁
  have hboth := SmallStep.sharp_small_embedded he hn hD hG hη hδ hδ' r₀ r₁
    (fun i hi ↦ hsam.observed ⟨i,hi⟩) hsam.iid_independent (fun i hi ↦ hsam.law ⟨i,hi⟩)
  change _ ≤ max (mean (η:=η) A I₀) (mean (η:=η) A I₁) ∧
    _ ≤ max (quant (η:=η) A δ I₀) (quant (η:=η) A δ I₁) at hboth
  obtain ⟨hb,hq⟩ := bounded_performance hA hη.le hG.le hD.le hδ.le
  exact ⟨SmallStep.worst_case_of_witnesses hb (mem_range_self I₀) (mem_range_self I₁) hboth.1,
    SmallStep.worst_case_of_witnesses hq (mem_range_self I₀) (mem_range_self I₁) hboth.2⟩

end Witnesses
end LastIterate.WorstCase
