module
public import LastIterate.Manuscript.BoundedWitness
public import LastIterate.Applications.ClassicalRuns
import all LastIterate.Lower.WorstCase
import all LastIterate.Manuscript.ConfidenceScalar
import all LastIterate.Manuscript.AverageConfidence

/-! The actual optimization over confidence-independent constant-step laws
in the bounded-domain proposition. The law is a function only of the
public input (and the globally fixed d,n,D,G). All admissible paths and
all independent-seed realizations of that law are quantified, including
all allowed subgradient selections. -/
public section
namespace LastIterate.ConstantConfidence
open Set MeasureTheory ProbabilityTheory Real WorstCase ClassicalSteps ConfidenceScalar

structure StepLaw where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  positive : ∀ᵐ η ∂law,0<η

instance (s : StepLaw) : IsProbabilityMeasure s.law := s.probability

noncomputable def StepLaw.fixed (η : ℝ) (hη : 0<η) : StepLaw :=
  ⟨Measure.dirac η,inferInstance,by simpa using hη⟩

abbrev Policy (d : ℕ) := PublicInput d → StepLaw

structure RandomRun {d : ℕ} (p : PublicInput d) (n : ℕ) where
  a : Procedure p n
  step : a.seed.space.carrier → ℝ
  step_measurable : Measurable step

variable {d n : ℕ} {D G : ℝ}

def RandomRun.hasLaw {p : PublicInput d} (R : RandomRun p n) (s : StepLaw) : Prop :=
  R.a.seed.law.map R.step=s.law

noncomputable abbrev RandomRun.measure (I : Instance d D G)
    (R : RandomRun I.publicProblem.publicInput n) :=
  R.a.seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.μ))

noncomputable def RandomRun.gap (I : Instance d D G)
    (R : RandomRun I.publicProblem.publicInput n)
    (ω : Stream I.publicProblem.publicInput R.a.seed n) :=
  excessRisk I.publicProblem.H I.μ I.publicProblem.loss (R.a.path n ω)

def RandomRun.actual (I : Instance d D G) (R : RandomRun I.publicProblem.publicInput n)
    (b : Bool) (hn : 0<n) : Prop :=
  (∀ᵐ ω ∂R.measure I,R.a.path 0 ω=I.publicProblem.start) ∧
  ∀ᵐ ω ∂R.measure I,∀ i<n,
    let f := fun v ↦ I.publicProblem.loss v (observation I.publicProblem.publicInput R.a.seed hn i ω)
    if b then ExactAt I.publicProblem.H f (R.a.path i ω) (R.a.path (i+1) ω) (R.step ω.1)
    else ProjectedAt I.publicProblem.H f (R.a.path i ω) (R.a.path (i+1) ω) (R.step ω.1) G

def diameterCondition (I : Instance d D G) : Prop :=
  ∀ x∈I.publicProblem.H,∀ y∈I.publicProblem.H,‖x-y‖≤2*D

def Uniform (d n : ℕ) (D G : ℝ) (b : Bool) (hn : 0<n) (J : Set ℝ)
    (policy : Policy d) (K : ℝ) : Prop :=
  ∀ I : Instance d D G, diameterCondition I →
    ∀ R : RandomRun I.publicProblem.publicInput n,
      R.hasLaw (policy I.publicProblem.publicInput) → R.actual I b hn →
      ∀ δ∈J,1-δ≤(R.measure I).real {w | R.gap I w≤K*confidenceRate n D G δ}

/-- The infimum concerns actual bounded instances and actual algorithm paths,
not an infimum of a derived sufficient numerical bound. -/
noncomputable def cost (d n : ℕ) (D G : ℝ) (b : Bool) (hn : 0<n) (J : Set ℝ) :=
  sInf {K : ℝ | 0≤K ∧ ∃ policy : Policy d,Uniform d n D G b hn J policy K}

theorem RandomRun.fixed_ae (I : Instance d D G) (R : RandomRun I.publicProblem.publicInput n)
    {η : ℝ} (hη : 0<η) (h : R.hasLaw (StepLaw.fixed η hη)) :
    ∀ᵐ ω ∂R.measure I,R.step ω.1=η := by
  have hp : ∀ᵐ u ∂R.a.seed.law,R.step u=η := by
    apply (ae_map_iff R.step_measurable.aemeasurable (measurableSet_singleton η)).mp
    rw [hasLaw,StepLaw.fixed] at h
    rw [h];simp
  exact measurePreserving_fst.quasiMeasurePreserving.ae hp

theorem RandomRun.fixed_run (I : Instance d D G) (R : RandomRun I.publicProblem.publicInput n)
    {b : Bool} (hn : 0<n) {η : ℝ} (hη : 0<η)
    (hlaw : R.hasLaw (StepLaw.fixed η hη)) (hR : R.actual I b hn) :
    FiniteSampleRun (R.measure I) I.μ I.publicProblem.H I.publicProblem.loss η G n I.publicProblem.start
       (seedInfo I.publicProblem.publicInput R.a.seed n) R.a.path
       (observation I.publicProblem.publicInput R.a.seed hn) := by
  let p := I.publicProblem
  let a := R.a
  let μs := Measure.pi (fun _ : Fin n ↦ I.μ)
  let P := R.measure I
  have hm (j : Fin n) : Measurable (coord p.publicInput a.seed j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hl (j : Fin n) : P.map (coord p.publicInput a.seed j) = I.μ :=
    ((measurePreserving_eval (fun _ : Fin n ↦ I.μ) j).comp
      (measurePreserving_snd (μ:=a.seed.law) (ν:=μs))).map_eq
  have hind : iIndepFun (coord p.publicInput a.seed (n:=n)) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hm j).aemeasurable)).mpr
    change P.map Prod.snd=Measure.pi (fun j : Fin n ↦ P.map (coord p.publicInput a.seed j))
    simp_rw [hl]
    exact (measurePreserving_snd (μ:=a.seed.law) (ν:=μs)).map_eq
  have hseed : Indep (seedInfo p.publicInput a.seed n).field
      (⨆ j : Fin n,p.samples.field.comap (coord p.publicInput a.seed j)) P := by
    have hfull : Indep (a.seed.space.field.comap (Prod.fst : Stream p.publicInput a.seed n→_))
        ((inferInstance : MeasurableSpace (Fin n→p.samples.carrier)).comap Prod.snd) P :=
      indepFun_prod (X:=id) (Y:=id) measurable_id measurable_id
    apply indep_of_indep_of_le hfull le_rfl
    apply iSup_le;intro j
    exact measurable_iff_comap_le.mp ((measurable_pi_apply j).comp (measurable_iff_comap_le.mpr le_rfl))
  have hfields : (fun i : Fin n ↦ (inferInstance : MeasurableSpace p.samples.carrier).comap
        (observation p.publicInput a.seed hn i.val)) =
        (fun i : Fin n ↦ p.samples.field.comap (coord p.publicInput a.seed i)) := by
    funext i;rw [observation_fin];rfl
  refine ⟨measurable_iff_comap_le.mp measurable_fst,?_,?_,?_,?_,hR.1,?_,?_⟩
  · simpa only [observation_fin] using hm
  · simpa only [observation_fin] using hind
  · simpa only [observation_fin] using hl
  · change Indep _ (iSup (fun i : Fin n ↦ (inferInstance : MeasurableSpace p.samples.carrier).comap
      (observation p.publicInput a.seed hn i.val))) _
    rw [hfields];exact hseed
  · intro t ht
    change Measurable[sampleHistory _ (fun i : Fin n ↦ (inferInstance : MeasurableSpace p.samples.carrier).comap
      (observation p.publicInput a.seed hn i.val)) t] (a.path t)
    rw [hfields];exact a.adapted t ht
  · filter_upwards [hR.2,R.fixed_ae I hη hlaw] with ω hRω hstep
    intro i hi v hv
    let x := a.path i ω
    let y := a.path (i+1) ω
    let z := observation p.publicInput a.seed hn i ω
    have hh := hRω i hi
    dsimp only at hh
    rw [hstep] at hh
    cases b with
    | true =>
      apply one_step hη (exact_model x.2 y.2 (I.data.sample_convex z) ?_ hh) hv
      intro u hu
      simpa only [norm_sub_rev u (x:Ambient d)] using I.data.sample_lipschitz x x.2 u hu z
    | false =>
      obtain ⟨g,hg,hs,hp⟩ := hh
      exact one_step hη (projected_model hη I.convex x.2 y.2 hg hs hp) hv

theorem diameter_cap (I : Instance d D G) (hG : 0≤G) (hdiam : diameterCondition I)
    (R : RandomRun I.publicProblem.publicInput n) (ω : Stream I.publicProblem.publicInput R.a.seed n) :
    R.gap I ω≤2*D*G := by
  obtain ⟨u,hu,hm⟩ := I.attained
  let x := R.a.path n ω
  unfold RandomRun.gap excessRisk
  rw [optimalRisk_eq_of_min hu hm]
  calc
    _ ≤ |populationRisk I.μ I.publicProblem.loss x-populationRisk I.μ I.publicProblem.loss u| :=
      le_abs_self _
    _ ≤ G*‖(x:Ambient d)-u‖ := I.data.abs_risk_sub_le x.2 hu
    _ ≤ G*(2*D) := mul_le_mul_of_nonneg_left (hdiam x x.2 u hu) hG
    _ = _ := by ring

/-- Specialize the precise main PAC guarantee to the deterministic-policy
case, then combine with the diameter cap. -/
theorem fixed_bounded_probability {d : ℕ} (hd : 0<d) : ∃ C : ℝ,0<C ∧
    ∀ {n : ℕ} {D G η δ : ℝ} {b : Bool} (hn : 0<n) (_ : 0<D) (_ : 0<G) (hη : 0<η)
      (_ : 0<δ) (_ : δ<1) (I : Instance d D G) (_ : diameterCondition I)
      (R : RandomRun I.publicProblem.publicInput n) (_ : R.hasLaw (StepLaw.fixed η hη))
      (_ : R.actual I b hn),
      let α := η*G/D
      1-δ≤(R.measure I).real
        {ω | R.gap I ω≤C*(D*G)*min 1 (1/((n:ℝ)*α)+α*log (exp 1/δ))} := by
  obtain ⟨C₀,hC₀,hmain⟩ := last_iterate_confidence.{0,0}
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  let j := (d:ℝ)*sqrt d
  have hj : 0≤j := by dsimp [j];positivity
  let H := (d:ℝ)^2+j*(1+log d)
  have hlogd := log_nonneg (Nat.one_le_cast.mpr hd : (1:ℝ)≤d)
  have hH : 0≤H := by dsimp [H];positivity
  let C := max 2 (C₀*(1+H))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro n D G η δ b hn hD hG hη hδ hδ' I hdiam R hlaw hrun α
  let t := log (exp 1/δ)
  have ht := log_delta hδ hδ'
  let a := D^2/(n*η)
  let c := η*G^2
  have ha : 0≤a := by dsimp [a];positivity
  have hc : 0≤c := by dsimp [c];positivity
  have he : log (exp 1*d/δ)=log d+t := by
    dsimp [t];rw [←log_mul hd₀.ne' (by positivity : exp 1/δ≠0)];congr 1;ring
  have hw : (d:ℝ)^2+j*(log d+t)≤H*t := by
    dsimp [H]
    nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_left ht (mul_nonneg hj hlogd)]
  have hr := R.fixed_run I hn hη hlaw hrun
  have hp := I.data
  rw [ambient_meas] at hr hp
  have hp' := (hmain hr hp hη hG I.convex I.closed I.attained I.within hd hn δ hδ hδ').2
  let U := C₀*(a+c*((d:ℝ)^2+j*(log d+t)))
  rw [he] at hp'
  have hu : U≤C₀*(1+H)*(a+c*t) := by
    dsimp [U]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hc) hC₀.le,
      mul_nonneg (mul_nonneg hC₀.le hH) ha,mul_nonneg (mul_nonneg hC₀.le hc) (zero_le_one.trans ht)]
  have hU : U≤C*(a+c*t) :=
    hu.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (add_nonneg ha (mul_nonneg hc (by linarith))))
  have hscale : a+c*t=D*G*(1/((n:ℝ)*α)+α*t) := by
    dsimp [a,c,α];field_simp
  have hbound : ∀ ω,R.gap I ω≤U → R.gap I ω≤C*(D*G)*min 1 (1/((n:ℝ)*α)+α*t) := by
    intro ω hh
    by_cases hα : (1:ℝ)≤1/((n:ℝ)*α)+α*t
    · rw [min_eq_left hα,mul_one]
      exact (diameter_cap I hG.le hdiam R ω).trans (by
        rw [mul_assoc 2];exact mul_le_mul_of_nonneg_right (le_max_left ..) (mul_nonneg hD.le hG.le))
    · rw [min_eq_right (le_of_not_ge hα)]
      exact hh.trans (hU.trans_eq (by rw [hscale];ring))
  exact hp'.trans (measureReal_mono hbound)

end LastIterate.ConstantConfidence
