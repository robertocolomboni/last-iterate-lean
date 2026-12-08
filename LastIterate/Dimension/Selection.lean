module
public import LastIterate.Applications.PublicProjected
public import LastIterate.Lower.SharpUpper
public import LastIterate.Localization.Updates
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.PublicProx

/-! The supremum over law-blind, stationary, *fixed bounded measurable
supporting selections*, as opposed to choosing a new slope along a path. -/
@[expose] public section
namespace LastIterate.Dimension
open Set MeasureTheory WorstCase ClassicalSteps PublicProx
open scoped RealInnerProductSpace
noncomputable section
variable {d n : ℕ} {D G η : ℝ}

structure Selector (p : PublicInput d) (G : ℝ) where
  g : p.H × p.samples.carrier → WorstCase.Ambient d
  measurable : Measurable g
  supports : Good p G → ∀ q, ‖g q‖≤G ∧ RelativeSupport p.H (extend p q.2) q.1 (g q)

def defaultSelector (p : PublicInput d) (hG : 0≤G) : Selector p G := by
  classical
  by_cases h : Good p G
  · let g := (public_slope p hG h).choose
    exact ⟨g,(public_slope p hG h).choose_spec.1,fun _ ↦ (public_slope p hG h).choose_spec.2⟩
  · exact ⟨fun _ ↦ 0,measurable_const,fun hh ↦ (h hh).elim⟩

def Selector.step {p : PublicInput d} (S : Selector p G) (η : ℝ) (q : p.H × p.samples.carrier) : p.H := by
  classical
  exact if h : Good p G then Localization.project h.closed h.convex ⟨p.start,p.start.2⟩
    ((q.1:WorstCase.Ambient d)-η • S.g q) else p.start

theorem Selector.step_measurable {p : PublicInput d} (S : Selector p G) :
    Measurable (S.step η) := by
  classical
  change Measurable (fun q ↦ S.step η q)
  by_cases h : Good p G
  · simp only [Selector.step,dite_eq_left h]
    exact (Localization.project_continuous ..).measurable.comp
      ((measurable_subtype_coe.comp measurable_fst).sub (S.measurable.const_smul η))
  · simp only [Selector.step,dite_eq_right h]; exact measurable_const

theorem Selector.step_projected {p : PublicInput d} (S : Selector p G) (h : Good p G)
    (q : p.H × p.samples.carrier) : ProjectedAt p.H (extend p q.2) q.1 (S.step η q) η G := by
  classical
  obtain ⟨hg,hs⟩ := S.supports h q
  refine ⟨S.g q,hg,hs,isMinOn_iff.mpr ?_⟩
  intro x hx
  simp only [Selector.step,dite_eq_left h]
  let y := (q.1:WorstCase.Ambient d)-η • S.g q
  have hv := Localization.project_reduces h.closed h.convex ⟨p.start,p.start.2⟩ y hx
  rw [norm_sub_rev y x] at hv
  linarith only [hv,sq_nonneg ‖(Localization.project h.closed h.convex ⟨p.start,p.start.2⟩ y:WorstCase.Ambient d)-x‖]

def fixedSeed : Seed := ⟨⟨Unit,inferInstance⟩,Measure.dirac (),inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))⟩
abbrev SelectionFamily (d : ℕ) (G : ℝ) := (p : PublicInput d) → Selector p G

def selectedLearner (S : SelectionFamily d G) (hn : 0<n) (D η : ℝ) : Learner d n D G η :=
  fun p ↦ ⟨fixedSeed,pathOf p fixedSeed hn ((S p).step η),pathOf_adapted p fixedSeed hn (S p).step_measurable⟩

theorem selected_run (S : SelectionFamily d G) (hn : 0<n) (hG : 0≤G) :
    ClassicalRun (D:=D) (G:=G) (η:=η) false hn (selectedLearner S hn D η) := by
  intro I
  refine ⟨ae_of_all _ fun _ ↦ rfl,ae_of_all _ ?_⟩
  intro w i _
  let p := I.publicProblem.publicInput
  let x := pathOf p fixedSeed hn ((S p).step η) i w
  let z := observation p fixedSeed hn i w
  have hp := (S p).step_projected (η:=η) (instance_good I hG) (x,z)
  obtain ⟨g,hg,hs,hm⟩ := hp
  refine ⟨g,hg,?_,hm⟩
  intro v hv
  have h := hs v hv
  change extend p z x+_≤extend p z v at h
  rw [extend_on p z x,extend_on p z ⟨v,hv⟩] at h
  exact h

def selectedWorst (d : ℕ) (hn : 0<n) (D G η : ℝ) :=
  sSup (range (fun S : SelectionFamily d G ↦ worstMean (D:=D) (G:=G) (η:=η) (selectedLearner S hn D η)))

theorem mean_le_selectedWorst (S : SelectionFamily d G) (hn : 0<n) (hη : 0<η) (hG : 0≤G)
    (I : Instance d D G) : mean (η:=η) (selectedLearner S hn D η) I≤selectedWorst d hn D G η := by
  have ha (T : SelectionFamily d G) := classical_admissible hη (selected_run (D:=D) T hn hG)
  have hb (T : SelectionFamily d G) : BddAbove (range (mean (D:=D) (G:=G) (η:=η) (selectedLearner T hn D η))) :=
    ⟨_,by rintro _ ⟨J,rfl⟩; exact mean_cap (ha T) hη.le hG J⟩
  refine (le_csSup (hb S) ⟨I,rfl⟩).trans (le_csSup ?_ ⟨S,rfl⟩)
  refine ⟨D*G+n*η*G^2,?_⟩
  rintro _ ⟨T,rfl⟩
  exact csSup_le ⟨_,⟨I,rfl⟩⟩ (by rintro _ ⟨J,rfl⟩; exact mean_cap (ha T) hη.le hG J)

end
end LastIterate.Dimension
