module
public import LastIterate.Applications.SquaredRules
import all LastIterate.Lower.PublicProx
import all LastIterate.Lower.WorstCase

/-! A prescribed stationary rule at one public problem can be used in
the genuinely law-independent family quantified by the classical
corollary; all its other public problems retain valid classical updates. -/
@[expose] public section
namespace LastIterate.Applications.Squared
open Set MeasureTheory Real WorstCase ClassicalSteps PublicProx
variable {d n : ℕ} {D G η : ℝ}

def Matches (p : PublicInput d) (b : Bool) (η G : ℝ) (T : p.H × p.samples.carrier → p.H) :=
  ∀ q : p.H × p.samples.carrier,∀ f : Ambient d → ℝ,(∀ v : p.H,f v=p.loss v q.2) →
    if b then ExactAt p.H f q.1 (T q) η else ProjectedAt p.H f q.1 (T q) η G

theorem change_extension (p : PublicInput d) (b : Bool) (T : p.H × p.samples.carrier → p.H)
    (h : ∀ q : p.H × p.samples.carrier,
      if b then ExactAt p.H (extend p q.2) q.1 (T q) η else ProjectedAt p.H (extend p q.2) q.1 (T q) η G) :
    Matches p b η G T := by
  intro q f hf
  have he (v : p.H) : f v=extend p q.2 v := (hf v).trans (extend_on p q.2 v).symm
  cases b with
  | true =>
    simp only [ite_true] at h ⊢
    apply isMinOn_iff.mpr;intro v hv
    change f (T q)+_≤f v+_
    rw [he (T q),he ⟨v,hv⟩];exact isMinOn_iff.mp (h q) v hv
  | false =>
    obtain ⟨g,hg,hs,hM⟩ := h q
    refine ⟨g,hg,?_,hM⟩;intro v hv
    rw [he q.1,he ⟨v,hv⟩];exact hs v hv

theorem prescribed_family (p : PublicInput d) (s : Seed) (hn : 0<n) (hη : 0<η) (hG : 0≤G) (b : Bool)
    {T : p.H × p.samples.carrier → p.H} (hm : Measurable T) (hT : Matches p b η G T) :
    ∃ A : Learner d n D G η, ClassicalRun (D:=D) (G:=G) (η:=η) b hn A ∧
      A p=⟨s,pathOf p s hn T,pathOf_adapted p s hn hm⟩ := by
  classical
  have fallback (q : PublicInput d) : ∃ U : q.H × q.samples.carrier → q.H,Measurable U ∧
      (Good q G → Matches q b η G U) := by
    cases b with
    | true =>
      let u := stationary q hη hG
      exact ⟨u.T,u.meas,fun h ↦ change_extension q true _ (fun k ↦ (u.prox h k).minimizes)⟩
    | false =>
      obtain ⟨u,hm',hh⟩ := projected_kernel q hη hG
      exact ⟨u,hm',fun h ↦ change_extension q false _ (hh h)⟩
  choose U₀ hu₀ h₀ using fallback
  let U (q : PublicInput d) : q.H × q.samples.carrier → q.H := if he : q=p then he.symm ▸ T else U₀ q
  have hn₀ (q) : Measurable (U q) ∧ (Good q G → Matches q b η G (U q)) := by
    by_cases he : q=p
    · subst q;simpa only [U,dite_eq_left rfl] using And.intro hm (fun _ : Good p G ↦ hT)
    · simpa only [U,dite_eq_right he] using And.intro (hu₀ q) (h₀ q)
  let A : Learner d n D G η := fun q ↦ ⟨s,pathOf q s hn (U q),pathOf_adapted q s hn (hn₀ q).1⟩
  refine ⟨A,?_,?_⟩
  · intro I
    refine ⟨ae_of_all _ (fun _ ↦ rfl),ae_of_all _ ?_⟩
    intro w i _
    let q := I.publicProblem.publicInput
    let u := (A q).path i w
    let z := observation q s hn i w
    exact (hn₀ q).2 (instance_good I hG) (u,z) (fun v ↦ I.publicProblem.loss v z) (fun _ ↦ rfl)
  · simp [A,U]

end LastIterate.Applications.Squared

