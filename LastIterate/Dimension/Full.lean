module
public import LastIterate.Dimension.FullWitness
public import LastIterate.Dimension.Selection
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.PublicProx

/-! The unrestricted lower bound on the actual worst expected excess:
singleton sample, public-input learner independent of the hidden law, same
bounded stationary selection at every date, and two genuine suprema. -/
@[expose] public section
namespace LastIterate.Dimension
open Set MeasureTheory WorstCase ClassicalSteps PublicProx
open scoped RealInnerProductSpace
noncomputable section
variable {d n : ℕ} {D G η : ℝ}

namespace Example
variable (X : Example d n D G η univ)

def problem : Problem d where
  samples := ⟨Unit,inferInstance⟩
  H := univ
  loss x _ := X.f x
  start := ⟨0,trivial⟩

theorem population_value (x : Ambient d) :
    populationRisk (Measure.dirac ()) X.problem.loss x=X.f x := by
  simp [populationRisk,problem]

theorem population_min : IsMinOn (populationRisk (Measure.dirac ()) X.problem.loss) univ X.minpoint := by
  apply isMinOn_iff.mpr; intro x hx
  rw [X.population_value,X.population_value]
  exact isMinOn_iff.mp X.minimizes x hx

def populationInstance (hG : 0≤G) : Instance d D G := by
  let p := X.problem
  have hp : PopulationLossOn p.H (Measure.dirac ()) p.loss G := by
    refine ⟨X.lip.continuousOn.domRestrict.measurable.comp measurable_fst,fun _ ↦ X.convex,?_,⟨0,trivial,integrable_const _⟩⟩
    intro x hx y hy _
    change |X.f x-X.f y|≤G*‖x-y‖
    simpa only [dist_eq_norm,Real.norm_eq_abs,Real.coe_toNNReal G hG] using X.lip.dist_le_mul x hx y hy
  refine ⟨p,Measure.dirac (),inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())),hp,isClosed_univ,convex_univ,
    ⟨X.minpoint,trivial,X.population_min⟩,?_⟩
  have hm : X.minpoint∈riskMinimizers p.H (Measure.dirac ()) p.loss :=
    ⟨trivial,(optimalRisk_eq_of_min (mem_univ _) X.population_min).symm⟩
  apply (Metric.infDist_le_dist_of_mem hm).trans
  simpa only [p,problem,dist_zero_left] using X.min_dist

def selector : Selector X.problem.publicInput G where
  g q := X.g q.1
  measurable := by
    have hg : @Measurable _ _ (instMeasurableSpaceAmbient d) (instMeasurableSpaceAmbient d) X.g := by
      rw [ambient_meas]; exact X.measurable
    exact hg.comp (measurable_subtype_coe.comp measurable_fst)
  supports _ q := ⟨X.unit _ trivial,fun v hv ↦ by
    rw [extend_on X.problem.publicInput q.2 q.1,extend_on X.problem.publicInput q.2 ⟨v,hv⟩]
    exact X.supports _ trivial _ trivial⟩

def family (hG : 0≤G) : SelectionFamily d G := by
  classical
  exact Function.update (fun p ↦ defaultSelector p hG) X.problem.publicInput X.selector

theorem family_at (hG : 0≤G) : X.family hG X.problem.publicInput=X.selector := by classical simp [family]

theorem family_step (hG : 0≤G) (q : X.problem.H × X.problem.samples.carrier) :
    (((X.family hG X.problem.publicInput).step η q):Ambient d)=(q.1:Ambient d)-η • X.g q.1 := by
  classical
  rw [X.family_at]
  have h := instance_good (X.populationInstance hG) hG
  change Good X.problem.publicInput G at h
  simp only [Selector.step,dite_eq_left h]
  exact Localization.project_fixed h.closed h.convex ⟨X.problem.start,X.problem.start.2⟩
    (mem_univ ((q.1:Ambient d)-η • X.g q.1))

theorem selected_path (hG : 0≤G) (hn : 0<n) (t : ℕ) (ht : t≤n)
    (w : Stream X.problem.publicInput fixedSeed n) :
    (((selectedLearner (X.family hG) hn D η X.problem.publicInput).path t w):Ambient d)=X.W t := by
  induction t with
  | zero => exact X.init.symm
  | succ t ih =>
    change (((X.family hG X.problem.publicInput).step η _):Ambient d)=X.W (t+1)
    rw [X.family_step,X.univ_step ⟨t,by omega⟩]
    have he := ih (by omega)
    change ((selectedLearner (X.family hG) hn D η X.problem.publicInput).path t w:Ambient d)-
      η • X.g ((selectedLearner (X.family hG) hn D η X.problem.publicInput).path t w)=_
    rw [he]

theorem selected_mean (hn : 0<n) (hG : 0≤G) :
    mean (η:=η) (selectedLearner (X.family hG) hn D η) (X.populationInstance hG)=X.gap := by
  let A := selectedLearner (X.family hG) hn D η
  let I := X.populationInstance hG
  have he (w : Stream I.publicProblem.publicInput (A I.publicProblem).seed n) : perf (η:=η) A I w=X.gap := by
    change populationRisk (Measure.dirac ()) X.problem.loss
      ((selectedLearner (X.family hG) hn D η X.problem.publicInput).path n w)-
      optimalRisk univ (Measure.dirac ()) X.problem.loss=_
    have ht := X.selected_path hG hn n le_rfl w
    have hopt := optimalRisk_eq_of_min (mem_univ _) X.population_min
    exact congrArg₂ (·-·) ((X.population_value _).trans (congrArg X.f ht)) (hopt.trans (X.population_value _))
  change (∫ w,perf (η:=η) A I w ∂experiment (η:=η) A I)=X.gap
  simp only [he,integral_const,probReal_univ,one_smul]
end Example

theorem dim_full {n d : ℕ} (hn : 0<n) (hd : 0<d) {D G η : ℝ} (hD : 0<D) (hG : 0<G) (hη : 0<η) :
    (1/1600:ℝ)*(min (D*G) (D^2/(n*η))+η*G^2*height d n)≤selectedWorst d hn D G η := by
  obtain ⟨X,hX⟩ := full_witness hd hn hD hG hη
  exact hX.trans ((X.selected_mean hn hG.le).ge.trans (mean_le_selectedWorst _ hn hη hG.le _))

end
end LastIterate.Dimension
