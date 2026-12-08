module
public import LastIterate.Applications.ClassicalRuns
public import LastIterate.Lower.MinimaxUpper
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.PublicProx

/-! An exact experiment with the manuscript's actual public-input
procedure, seed and IID product sampling law. Enlarging D,G leaves the
problem, law, path, and prescribed eta definitionally unchanged. -/
@[expose] public section
namespace LastIterate.Exact
open WorstCase Set MeasureTheory ClassicalSteps
noncomputable section
variable {n d : ℕ} {D G η : ℝ}

def InstanceLarge (I : Instance d D G) {D' G' : ℝ} (hD : D≤D') (hG : G≤G') : Instance d D' G' where
  publicProblem := I.publicProblem
  μ := I.μ
  probability := I.probability
  data := ⟨I.data.joint_measurable,I.data.sample_convex,fun x hx y hy z ↦
    (I.data.sample_lipschitz x hx y hy z).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)),I.data.anchor⟩
  closed := I.closed
  convex := I.convex
  attained := I.attained
  within := I.within.trans hD

structure ExactCase (d : ℕ) (hn : 0<n) (D G η : ℝ) where
  I : Instance d D G
  A : Learner d n D G η
  init : ∀ᵐ w ∂experiment (η:=η) A I, (A I.publicProblem).path 0 w=I.publicProblem.start
  exacts : ∀ᵐ w ∂experiment (η:=η) A I, ∀ i<n, let a := A I.publicProblem
    IsMinOn (fun v ↦ I.publicProblem.loss v (observation I.publicProblem.publicInput a.seed hn i w)+
      ‖v-(a.path i w:WorstCase.Ambient d)‖^2/(2*η)) I.publicProblem.H (a.path (i+1) w)

namespace ExactCase
variable {hn : 0<n} (X : ExactCase d hn D G η)
def ofClassical (A : Learner d n D G η) (ha : ClassicalRun (D:=D) (G:=G) (η:=η) true hn A)
    (I : Instance d D G) : ExactCase d hn D G η :=
  ⟨I,A,(ha I).1,(ha I).2⟩
def value := mean (η:=η) X.A X.I
theorem law_large {D' G' : ℝ} (hD : D≤D') (hG : G≤G') :
    experiment (D:=D') (G:=G') (η:=η) X.A (InstanceLarge X.I hD hG)=experiment (D:=D) (G:=G) (η:=η) X.A X.I := by
  unfold experiment; rfl
def large {D' G' : ℝ} (hD : D≤D') (hG : G≤G') : ExactCase d hn D' G' η :=
  ⟨InstanceLarge X.I hD hG,X.A,by rw [X.law_large]; exact X.init,by rw [X.law_large]; exact X.exacts⟩
theorem value_large {D' G' : ℝ} (hD : D≤D') (hG : G≤G') : (X.large hD hG).value=X.value := by
  change mean (D:=D') (G:=G') (η:=η) X.A (InstanceLarge X.I hD hG)=mean (D:=D) (G:=G) (η:=η) X.A X.I
  rw [mean,mean,X.law_large hD hG]
  simp only [perf,InstanceLarge]
  rfl

theorem cap (hη : 0<η) (hG : 0≤G) : X.value≤D*G+n*η*G^2 := by
  let I := X.I
  let p := I.publicProblem
  let a := X.A p
  let P := experiment (η:=η) X.A I
  let f := perf (η:=η) X.A I
  have hm : Measurable f :=
    ((I.data.lipschitzOnWith hG).continuousOn.domRestrict.measurable.comp
      (MinimaxUpper.measurable_path_public p.publicInput a le_rfl)).sub measurable_const
  have hb : ∀ᵐ w ∂P, 0≤f w ∧ f w≤D*G+n*η*G^2 := by
    filter_upwards [X.init,X.exacts] with w h0 hex
    have hs : HasSteps p.H (fun t ↦ (a.path t w:WorstCase.Ambient d))
        (fun i v ↦ p.loss v (observation p.publicInput a.seed hn i w)) η G n := by
      intro i hi v hv
      let z := observation p.publicInput a.seed hn i w
      apply one_step hη (exact_model (a.path i w).2 (a.path (i+1) w).2 (I.data.sample_convex z) _ (hex i hi)) hv
      intro u hu
      simpa only [norm_sub_rev u (a.path i w:WorstCase.Ambient d)] using I.data.sample_lipschitz _ (a.path i w).2 u hu z
    refine ⟨excessRisk_nonneg (a.path n w).2 I.attained,hs.population_excess_cap I.data hη.le hG
      (fun t _ ↦ (a.path t w).2) I.closed I.attained ?_ le_rfl⟩
    change Metric.infDist ((X.A X.I.publicProblem).path 0 w:WorstCase.Ambient d) _≤D
    rw [h0]; exact I.within
  have hi := (integrable_const (μ:=P) (D*G+n*η*G^2)).mono' hm.aestronglyMeasurable
    (hb.mono fun w hw ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2)
  change (∫ w,f w ∂P)≤_
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae hi (integrable_const _) (hb.mono fun _ h ↦ h.2)
end ExactCase
end
end LastIterate.Exact
