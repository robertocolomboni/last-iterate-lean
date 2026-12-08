module
public import LastIterate.Applications.Bundle
public import LastIterate.Applications.CompositeMinimax
public import LastIterate.Lower.SharpMain
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.SmallStep
import all LastIterate.Applications.CompositeMinimax

/-! Two explicit applications of sharpness in Sections 5.3 and 5.4
of the revised manuscript. For the composite case, the choice of rule can
depend on the public regularizer and on both public slope budgets.
Restrict that very same rule to the zero regularizer before invoking the
universal lower bound. -/
@[expose] public section
namespace LastIterate.Applications
open Set MeasureTheory WorstCase ClassicalSteps
open scoped RealInnerProductSpace

variable {d n : ℕ} {D G η : ℝ}

def BundleRun (hn : 0<n) (A : Learner d n D G η) : Prop :=
  ∀ I : Instance d D G,
    let p := I.publicProblem
    let a := A p
    let P := experiment (η:=η) A I
    (∀ᵐ ω ∂P,a.path 0 ω=p.start) ∧
    ∀ᵐ ω ∂P,∀ i<n,
      let x := (a.path i ω:Ambient d)
      let w := (a.path (i+1) ω:Ambient d)
      let f := fun v ↦ p.loss v (observation p.publicInput a.seed hn i ω)
      ∃ (g : Ambient d) (B : List (Ambient d → ℝ)), ‖g‖≤G ∧
        RelativeSupport p.H f x g ∧
        (∀ b∈B,ConvexOn ℝ p.H b) ∧ (∀ b∈B,∀ v∈p.H,b v≤f v) ∧
        IsMinOn (fun v ↦ bundle (plane f x g) B v+‖v-x‖^2/(2*η)) p.H w

theorem bundle_admissible {hn : 0<n} {A : Learner d n D G η} (hη : 0<η)
    (hA : BundleRun (D:=D) (G:=G) (η:=η) hn A) :
    Admissible (D:=D) (G:=G) (η:=η) hn A := by
  intro I
  refine ⟨(hA I).1,?_⟩
  filter_upwards [(hA I).2] with ω hw
  intro i hi u hu
  obtain ⟨g,B,hg,hs,hcv,hb,hm⟩ := hw i hi
  exact one_step hη (bundle_model I.convex ((A I.publicProblem).path i ω).2
    ((A I.publicProblem).path (i+1) ω).2 hg hs B hcv hb hm) hu

theorem bundle_fixed_sharp {d : ℕ} (hd : 0<d) :
    ∃ K : ℝ,0<K ∧ ∀ {n : ℕ} {D G η : ℝ} (hn : 0<n),0<D → 0<G → 0<η →
      ∀ A : Learner d n D G η,BundleRun (D:=D) (G:=G) (η:=η) hn A →
        ((1/40:ℝ)*meanRate n D G η≤worstMean (D:=D) (G:=G) (η:=η) A ∧
          worstMean (D:=D) (G:=G) (η:=η) A≤K*meanRate n D G η) ∧
        ∀ δ : ℝ,0<δ → δ≤1/8 →
          (1/40:ℝ)*quantRate n D G η δ≤worstQuant (D:=D) (G:=G) (η:=η) A δ ∧
          worstQuant (D:=D) (G:=G) (η:=η) A δ≤K*quantRate n D G η δ := by
  obtain ⟨K,hK,hs⟩ := sharp hd
  exact ⟨K,hK,fun hn hD hG hη A hA ↦ hs hn hD hG hη A (bundle_admissible hη hA)⟩

namespace Composite

abbrev StepReader (d n : ℕ) := (p : PublicInput d) → (p.H → ℝ) → ℝ → ℝ → Procedure p n
abbrev SplitInstance (d : ℕ) (D G : ℝ) := Σ I : Instance d D G,Decomposition I

def splitProc (A : StepReader d n) (J : SplitInstance d D G) : Procedure J.1.publicProblem.publicInput n :=
  A J.1.publicProblem (fun v ↦ J.2.r v) J.2.Gf J.2.Gr

noncomputable def splitExperiment (A : StepReader d n) (J : SplitInstance d D G) :
    Measure (Stream J.1.publicProblem.publicInput (splitProc A J).seed n) :=
  (splitProc A J).seed.law.prod (Measure.pi (fun _ : Fin n ↦ J.1.μ))

instance splitExperiment_prob (A : StepReader d n) (J : SplitInstance d D G) :
    IsProbabilityMeasure (splitExperiment A J) := by unfold splitExperiment; infer_instance

noncomputable def splitPerf (A : StepReader d n) (J : SplitInstance d D G)
    (ω : Stream J.1.publicProblem.publicInput (splitProc A J).seed n) :=
  excessRisk J.1.publicProblem.H J.1.μ J.1.publicProblem.loss ((splitProc A J).path n ω)

noncomputable def splitMean (A : StepReader d n) (J : SplitInstance d D G) :=
  ∫ ω,splitPerf A J ω ∂splitExperiment A J

noncomputable def splitQuant (A : StepReader d n) (δ : ℝ) (J : SplitInstance d D G) :=
  SmallStep.upperQuantile (splitExperiment A J) (splitPerf A J) δ

noncomputable def splitWorstMean (A : StepReader d n) (D G : ℝ) :=
  sSup (range (splitMean (D:=D) (G:=G) A))

noncomputable def splitWorstQuant (A : StepReader d n) (D G δ : ℝ) :=
  sSup (range (splitQuant (D:=D) (G:=G) A δ))

def PartialRun (hn : 0<n) (D G η : ℝ) (A : StepReader d n) : Prop :=
  ∀ J : SplitInstance d D G,
    let p := J.1.publicProblem
    let a := splitProc A J
    let P := splitExperiment A J
    (∀ᵐ ω ∂P,a.path 0 ω=p.start) ∧
    ∀ᵐ ω ∂P,∀ i<n,
      let x := (a.path i ω:Ambient d)
      let w := (a.path (i+1) ω:Ambient d)
      let f := fun v ↦ p.loss v (observation p.publicInput a.seed hn i ω)-J.2.r v
      ∃ g : Ambient d, ‖g‖≤J.2.Gf ∧ RelativeSupport p.H f x g ∧
        IsMinOn (fun v ↦ J.2.r v+‖v-(x-η•g)‖^2/(2*η)) p.H w

theorem partial_run_steps {hn : 0<n} {A : StepReader d n}
    (hη : 0<η) (hA : PartialRun hn D G η A) (J : SplitInstance d D G) :
    ∀ᵐ ω ∂splitExperiment A J,
      HasSteps J.1.publicProblem.H (fun i ↦ ((splitProc A J).path i ω:Ambient d))
        (fun i v ↦ J.1.publicProblem.loss v
          (observation J.1.publicProblem.publicInput (splitProc A J).seed hn i ω)) η G n := by
  filter_upwards [(hA J).2] with ω hw
  intro i hi u hu
  obtain ⟨g,hg,hs,hm⟩ := hw i hi
  let a := splitProc A J
  let x := (a.path i ω:Ambient d)
  let w := (a.path (i+1) ω:Ambient d)
  let f := fun v ↦ J.1.publicProblem.loss v (observation J.1.publicProblem.publicInput a.seed hn i ω)-J.2.r v
  have hl (v : Ambient d) (hv : v∈J.1.publicProblem.H) :
      |J.2.r x-J.2.r v|≤J.2.Gr*‖v-x‖ := by
    rw [norm_sub_rev]
    exact J.2.regLip x (a.path i ω).2 v hv
  have hstep := one_step hη (partial_step (f:=f) hη (a.path i ω).2
    (a.path (i+1) ω).2 hg hs J.2.regConvex hl hm (w:=w)) hu
  have hsq : (J.2.Gf+J.2.Gr)^2≤G^2 :=
    pow_le_pow_left₀ (add_nonneg J.2.nonneg.1 J.2.nonneg.2) J.2.budget 2
  dsimp [f] at hstep
  simp only [sub_add_cancel] at hstep
  exact hstep.trans (by linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg η)])

def zeroReaderSteps (A : StepReader d n) (D G η : ℝ) : Learner d n D G η :=
  fun p ↦ A p (fun _ ↦ 0) G 0

theorem zero_admissible {hn : 0<n} {A : StepReader d n}
    (hη : 0<η) (hG : 0≤G) (hA : PartialRun hn D G η A) :
    Admissible (D:=D) (G:=G) (η:=η) hn (zeroReaderSteps A D G η) := by
  intro I
  let J : SplitInstance d D G := ⟨I,zeroSplit I hG⟩
  exact ⟨(hA J).1,partial_run_steps hη hA J⟩

theorem split_cap {hn : 0<n} {A : StepReader d n}
    (hη : 0<η) (hG : 0≤G) (hA : PartialRun hn D G η A) (J : SplitInstance d D G) :
    ∀ᵐ ω ∂splitExperiment A J,0≤splitPerf A J ω ∧ splitPerf A J ω≤D*G+n*η*G^2 := by
  filter_upwards [(hA J).1,partial_run_steps hη hA J] with ω h₀ hs
  refine ⟨excessRisk_nonneg ((splitProc A J).path n ω).2 J.1.attained,?_⟩
  exact hs.population_excess_cap J.1.data hη.le hG (fun i _ ↦ ((splitProc A J).path i ω).2)
    J.1.closed J.1.attained (by rw [h₀];exact J.1.within) le_rfl

theorem split_measurable (A : StepReader d n) (J : SplitInstance d D G) (hG : 0≤G) :
    Measurable (splitPerf A J) := by
  let p := J.1.publicProblem.publicInput
  let a := splitProc A J
  have hseed : (seedInfo p a.seed n).field≤(inferInstance : MeasurableSpace (Stream p a.seed n)) :=
    measurable_iff_comap_le.mp measurable_fst
  have hcoord (i : Fin n) : p.samples.field.comap (coord p a.seed i)≤
      (inferInstance : MeasurableSpace (Stream p a.seed n)) :=
    measurable_iff_comap_le.mp ((measurable_pi_apply i).comp measurable_snd)
  have hw := (a.adapted n le_rfl).mono (sampleHistory_le hseed hcoord n) le_rfl
  exact ((J.1.data.lipschitzOnWith hG).continuousOn.domRestrict.measurable.comp hw).sub_const _

theorem split_mean_cap {hn : 0<n} {A : StepReader d n}
    (hη : 0<η) (hG : 0≤G) (hA : PartialRun hn D G η A) (J : SplitInstance d D G) :
    splitMean A J≤D*G+n*η*G^2 := by
  have hc := split_cap hη hG hA J
  have hi : Integrable (splitPerf A J) (splitExperiment A J) := by
    apply (integrable_const (D*G+n*η*G^2)).mono' (split_measurable A J hG).aestronglyMeasurable
    filter_upwards [hc] with ω h
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  simpa [splitMean] using integral_mono_ae hi (integrable_const (D*G+n*η*G^2)) (hc.mono fun _ h ↦ h.2)

theorem split_quant_cap {hn : 0<n} {A : StepReader d n} {δ : ℝ}
    (hη : 0<η) (hD : 0≤D) (hG : 0≤G) (hδ : 0≤δ)
    (hA : PartialRun hn D G η A) (J : SplitInstance d D G) :
    splitQuant A δ J≤D*G+n*η*G^2 := by
  unfold splitQuant SmallStep.upperQuantile
  apply csInf_le
  · exact ⟨0,fun _ h ↦ h.1⟩
  · refine ⟨by positivity,?_⟩
    have he : {ω | splitPerf A J ω≤D*G+n*η*G^2}=ᵐ[splitExperiment A J] univ := by
      filter_upwards [split_cap hη hG hA J] with ω h
      simp [h.2]
    rw [measureReal_congr he,probReal_univ]
    linarith

/-- The fixed-step lower bounds apply to every split-aware rule satisfying
the actual partial update. The two suprema are over all decompositions
of admissible statistical instances, not a public-input class with r hidden. -/
theorem composite_fixed_lower {δ : ℝ} (hd : 0<d) (hn : 0<n)
    (hD : 0<D) (hG : 0<G) (hη : 0<η) (hδ : 0<δ) (hδ' : δ≤1/8)
    (A : StepReader d n) (hA : PartialRun hn D G η A) :
    (1/40:ℝ)*meanRate n D G η≤splitWorstMean A D G ∧
      (1/40:ℝ)*quantRate n D G η δ≤splitWorstQuant A D G δ := by
  let A₀ := zeroReaderSteps A D G η
  obtain ⟨K,_,hs⟩ := sharp hd
  obtain ⟨hm,hq⟩ := hs hn hD hG hη A₀ (zero_admissible hη hG.le hA)
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hd
  let I₀ := coinInstance e he D G hD.le hG.le
  have hb₁ : BddAbove (range (splitMean (D:=D) (G:=G) A)) := ⟨D*G+n*η*G^2,by
    rintro _ ⟨J,rfl⟩
    exact split_mean_cap hη hG.le hA J⟩
  have hb₂ : BddAbove (range (splitQuant (D:=D) (G:=G) A δ)) := ⟨D*G+n*η*G^2,by
    rintro _ ⟨J,rfl⟩
    exact split_quant_cap hη hD.le hG.le hδ.le hA J⟩
  refine ⟨hm.1.trans ?_,(hq δ hδ hδ').1.trans ?_⟩
  · unfold worstMean splitWorstMean
    refine csSup_le (s:=range (mean (D:=D) (G:=G) (η:=η) A₀)) ⟨_,I₀,rfl⟩ ?_
    rintro _ ⟨I,rfl⟩
    exact le_csSup hb₁ ⟨⟨I,zeroSplit I hG.le⟩,rfl⟩
  · unfold worstQuant splitWorstQuant
    refine csSup_le (s:=range (quant (D:=D) (G:=G) (η:=η) A₀ δ)) ⟨_,I₀,rfl⟩ ?_
    rintro _ ⟨I,rfl⟩
    exact le_csSup hb₂ ⟨⟨I,zeroSplit I hG.le⟩,rfl⟩

end Composite
end LastIterate.Applications
