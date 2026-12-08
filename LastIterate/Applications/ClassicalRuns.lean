module
public import LastIterate.Applications.ClassicalSteps
public import LastIterate.Lower.PublicProx
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.PublicProx

/-! The two classical methods are conditions on the actual updates of one
public-input learner across all hidden laws. No particular tie-breaking of
the bounded relative supporting slope is fixed by the upper bound. -/
@[expose] public section
namespace LastIterate.ClassicalSteps
open Set MeasureTheory WorstCase
variable {d n : ℕ} {D G η : ℝ}
abbrev ExactAt (H : Set (Ambient d)) (f : Ambient d → ℝ) (x w : Ambient d) (η : ℝ) :=
  IsMinOn (fun v ↦ f v+‖v-x‖^2/(2*η)) H w
def ProjectedAt (H : Set (Ambient d)) (f : Ambient d → ℝ) (x w : Ambient d) (η G : ℝ) :=
  ∃ g : Ambient d, ‖g‖≤G ∧ RelativeSupport H f x g ∧ IsMinOn (fun v ↦ ‖v-(x-η•g)‖^2) H w
/-- `true` means sample proximal point; `false` means projected subgradient.
We prove the result even when the witness slope is not specified: in
particular it covers every measurable choice allowed by the paper. The
iterates themselves are always adapted in the paper's filtration. -/
def ClassicalRun (exact : Bool) (hn : 0<n) (A : Learner d n D G η) : Prop :=
  ∀ I : Instance d D G,
    let p := I.publicProblem
    let a := A p
    let P := experiment (η:=η) A I
    (∀ᵐ w ∂P, a.path 0 w=p.start) ∧
    (∀ᵐ w ∂P, ∀ i<n,
      let f := fun v ↦ p.loss v (observation p.publicInput a.seed hn i w)
      if exact then ExactAt p.H f (a.path i w) (a.path (i+1) w) η
      else ProjectedAt p.H f (a.path i w) (a.path (i+1) w) η G)

theorem classical_admissible {b : Bool} {hn : 0<n} {A : Learner d n D G η}
    (hη : 0<η) (h : ClassicalRun (D:=D) (G:=G) (η:=η) b hn A) :
    Admissible (D:=D) (G:=G) (η:=η) hn A := by
  intro I; obtain ⟨hi,hs⟩ := h I
  refine ⟨hi,?_⟩; filter_upwards [hs] with w hw
  intro i hin v hv
  let a := A I.publicProblem
  let x := a.path i w
  let y := a.path (i+1) w
  let z := observation I.publicProblem.publicInput a.seed hn i w
  have hh := hw i hin
  cases b with
  | true =>
    apply one_step hη (exact_model x.2 y.2 (I.data.sample_convex z) ?_ hh) hv
    intro u hu; simpa only [norm_sub_rev u (x:Ambient d)] using I.data.sample_lipschitz x x.2 u hu z
  | false =>
    obtain ⟨g,hg,hs',hp⟩ := hh
    exact one_step hη (projected_model hη I.convex x.2 y.2 hg hs' hp) hv

theorem public_exact (s : Seed) (hn : 0<n) (hη : 0<η) (hG : 0≤G) :
    ClassicalRun (d:=d) (D:=D) (G:=G) (η:=η) true hn (PublicProx.learner s hn hη hG) := by
  intro I; refine ⟨ae_of_all _ (fun _ ↦ rfl),ae_of_all _ ?_⟩
  intro w i _
  let p := I.publicProblem.publicInput
  let T := PublicProx.stationary p hη hG
  let x := PublicProx.path p s hn T i w
  let z := observation p s hn i w
  have hh := (T.prox (PublicProx.instance_good I hG) (x,z)).minimizes
  change ExactAt p.H (fun v ↦ I.publicProblem.loss v z) x (T.T (x,z)) η
  apply isMinOn_iff.mpr; intro v hv
  have h' := isMinOn_iff.mp hh v hv
  change PublicProx.extend p z (T.T (x,z))+_ ≤ PublicProx.extend p z v+_ at h'
  rw [PublicProx.extend_on p z (T.T (x,z)),PublicProx.extend_on p z ⟨v,hv⟩] at h'
  exact h'
end LastIterate.ClassicalSteps
