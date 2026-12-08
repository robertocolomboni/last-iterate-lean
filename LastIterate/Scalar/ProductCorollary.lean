module

public import LastIterate.Scalar.ProductDistance
public import LastIterate.Scalar.ProductExamples

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence. -/
public section
namespace LastIterate.Scalar.Product
open Set Filter MeasureTheory ProbabilityTheory Real Metric
open scoped BigOperators
universe u v
variable {Z : Type u} {Ω : Type v} [MeasurableSpace Z] [MeasurableSpace Ω]
variable {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
variable {d n : ℕ} {I : Fin d → Set ℝ} {f : Fin d → ℝ → Z → ℝ} {L : Fin d → Z → ℝ}

structure IntervalData (μ : Measure Z) (I : Fin d → Set ℝ) (f : Fin d → ℝ → Z → ℝ)
    (L : Fin d → Z → ℝ) (r : Box I) : Prop where
  closed : ∀ j,IsClosed (I j)
  intervals : ∀ j,Convex ℝ (I j)
  anchor : Integrable (total f (ambient r)) μ
  joint : Measurable (fun q : Box I × Z ↦ total f (ambient q.1) q.2)
  convex : ∀ j z,ConvexOn ℝ (I j) (fun v ↦ f j v z)
  lip : ∀ j z,LipschitzOnWith (L j z).toNNReal (fun v ↦ f j v z) (I j)
  nonneg : ∀ j z,0≤L j z
  measurable : ∀ j,Measurable (L j)

omit [IsProbabilityMeasure μ] in
theorem IntervalData.uniform {r : Box I} (a : IntervalData μ I f L r)
    (g : Fin d → ℝ) (hg : ∀ j z,L j z≤g j) : UniformData μ I f L g r :=
  ⟨a.closed,a.intervals,a.anchor,a.joint,a.convex,a.lip,a.nonneg,hg⟩

/-- The five clauses cover the finite-moment bounded box, uniform
slopes on any closed intervals, the bounded-box pathwise cap, and
verification of the two named algorithms at their actual updates. -/
structure ProductConclusions (K : ℝ) (P : Measure Ω) (μ : Measure Z) (I : Fin d → Set ℝ)
    (f : Fin d → ℝ → Z → ℝ) (L : Fin d → Z → ℝ) (η : ℝ) (n : ℕ)
    (w : Box I) (W : ℕ → Ω → Box I) : Prop where
  bounded : ∀ a b : Fin d → ℝ,(∀ j,I j=Icc (a j) (b j)) → ∀ M : ℝ,
    Integrable (fun z ↦ ∑ j,L j z^2) μ → (∫ z,∑ j,L j z^2 ∂μ)≤M^2 →
    (∫ ω,excessRisk (domain I) μ (total f) (ambient (W n ω)) ∂P) ≤
      (∑ j,(b j-a j)^2)/(2*n*η)+5*η*M^2
  uniformRates : ∀ g : Fin d → ℝ,(∀ j z,L j z≤g j) → ∀ D G : ℝ,0≤G → (∑ j,(g j)^2)≤G^2 →
    (∃ u∈euclideanDomain I,IsMinOn (populationRisk μ (euclideanLoss f)) (euclideanDomain I) u) →
    infDist (euclideanPoint w) (riskMinimizers (euclideanDomain I) μ (euclideanLoss f))≤D →
    let X ω := excessRisk (domain I) μ (total f) (ambient (W n ω))
    (∫ ω,X ω ∂P)≤K*(D^2/(n*η)+η*G^2) ∧ ∀ δ : ℝ,0<δ → δ<1 →
      P.real {ω | K*(D^2/(n*η)+η*G^2*log (exp 1/δ))<X ω}≤δ ∧
      1-δ≤P.real {ω | X ω≤K*(D^2/(n*η)+η*G^2*log (exp 1/δ))}
  pathwiseCap : ∀ b g : Fin d → ℝ,(∀ j (x y : I j),|x.val-y.val|≤b j) → (∀ j z,L j z≤g j) →
    ∀ B G : ℝ,0≤B → 0≤G → (∑ j,(b j)^2)≤B^2 → (∑ j,(g j)^2)≤G^2 →
    ∀ x : Box I,excessRisk (domain I) μ (total f) (ambient x)≤B*G
  proximal : ∀ (z : Z) (v x : Box I),
    IsMinOn (fun y ↦ total f y z+(∑ j,(y j-(v j:ℝ))^2)/(2*η)) (domain I) (ambient x) →
    ∀ j (u : I j),2*η*(f j (v j) z-f j u z) ≤ ((v j:ℝ)-u)^2-((x j:ℝ)-u)^2+η^2*(L j z)^2
  projected : ∀ (z : Z) (v x : Box I) (s : Fin d → ℝ),(∀ j,|s j|≤L j z) →
    (∀ j u,u∈I j → f j (v j) z+s j*(u-(v j:ℝ))≤f j u z) →
    IsMinOn (fun y ↦ ∑ j,(y j-((v j:ℝ)-η*s j))^2) (domain I) (ambient x) →
    ∀ j (u : I j),2*η*(f j (v j) z-f j u z) ≤ ((v j:ℝ)-u)^2-((x j:ℝ)-u)^2+η^2*(L j z)^2

/-- One numerical constant simultaneously gives all conclusions,
including for arbitrarily many mutually dependent coordinates. -/
theorem scalar_product : ∃ K : ℝ,0<K ∧
    ∀ {Z : Type u} {Ω : Type v} [MeasurableSpace Z] [MeasurableSpace Ω]
      {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
      {d n : ℕ} {I : Fin d → Set ℝ} {f : Fin d → ℝ → Z → ℝ} {L : Fin d → Z → ℝ}
      {η : ℝ} {r w : Box I} {seed : InitialInformation Ω} {W : ℕ → Ω → Box I} {z : ℕ → Ω → Z},
      IntervalData μ I f L r → JointRun P μ I f η L n w seed W z → 0<η → 0<n →
        ProductConclusions K P μ I f L η n w W := by
  obtain ⟨C,hC,main⟩ := last_iterate_confidence.{u,v}
  refine ⟨exp 1*(4100*C),by positivity,?_⟩
  intro Z Ω mZ mΩ μ hμ P hP d n I f L η r w seed W z a run hη hn
  constructor
  · intro c b hI M hi hM
    replace hI : I=fun j ↦ Icc (c j) (b j) := funext hI
    subst I
    have hw := (run.adapted n le_rfl).mono
      (sampleHistory_le run.seed_le (fun j ↦ measurable_iff_comap_le.mp (run.observed j)) n) le_rfl
    exact bounded_box r a.anchor a.joint a.convex a.lip a.nonneg a.measurable hi hM hη hn
      (fun i ↦ W i.val) hw (fun i ↦ z i.val) run.observed run.independent run.law
      (run.steps.mono fun ω h i ↦ h i.val i.isLt)
  · intro g hg D G hG hs hatt hD
    let data := a.uniform g hg
    obtain ⟨p,hmin,hd⟩ := data.nearest w hG hs hatt hD
    exact data.total_rates main hC run p hmin hd hs hη hn
  · intro b g hb hg B G hB hG hsB hsG
    exact (a.uniform g hg).box_cap hb hB hG hsB hsG
  · intro z v x h
    exact exact_component_steps hη (fun j y ↦ f j y z) (fun j ↦ L j z)
      (fun j ↦ a.convex j z) (fun j ↦ a.lip j z) (fun j ↦ a.nonneg j z) v x h
  · intro z v x s hg hs h
    exact projected_component_steps a.intervals hη (fun j y ↦ f j y z) (fun j ↦ L j z) s v x hg hs h

end LastIterate.Scalar.Product
