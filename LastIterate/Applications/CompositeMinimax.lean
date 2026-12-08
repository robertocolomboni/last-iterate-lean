module
public import LastIterate.Applications.Partial
public import LastIterate.Lower.AffineMinimax
import all LastIterate.Lower.AffineMinimax
/-! Minimax lower bounds when the decomposition itself is public.
Restricting an arbitrary learner to r=0 retains all the affine testing
instances, even though the original learner can use r in its decisions. -/
@[expose] public section
namespace LastIterate.Applications.Composite
open Set Real MeasureTheory WorstCase AffineMinimax
open scoped ENNReal
variable {d n : ℕ} {D G : ℝ}
/-- The learner sees the total sample loss and r on H. This is equivalent
to seeing f and r on H since f is the total loss minus r there. -/
abbrev Reader (d n : ℕ) := (p : PublicInput d) → (p.H → ℝ) → FullProcedure p n

structure Decomposition (I : Instance d D G) where
  r : Ambient d → ℝ
  Gf : ℝ
  Gr : ℝ
  nonneg : 0≤Gf ∧ 0≤Gr
  budget : Gf+Gr≤G
  regConvex : ConvexOn ℝ I.publicProblem.H r
  regLip : ∀ x∈I.publicProblem.H,∀ y∈I.publicProblem.H,|r x-r y|≤Gr*‖x-y‖
  dataConvex : ∀ z,ConvexOn ℝ I.publicProblem.H (fun x ↦ I.publicProblem.loss x z-r x)
  dataLip : ∀ x∈I.publicProblem.H,∀ y∈I.publicProblem.H,∀ z,
    |(I.publicProblem.loss x z-r x)-(I.publicProblem.loss y z-r y)|≤Gf*‖x-y‖

def zeroSplit (I : Instance d D G) (hG : 0≤G) : Decomposition I where
  r _ := 0
  Gf := G
  Gr := 0
  nonneg := ⟨hG,le_rfl⟩
  budget := by simp
  regConvex := convexOn_const _ I.convex
  regLip := by simp
  dataConvex z := by simpa only [sub_zero] using I.data.sample_convex z
  dataLip := by simpa only [sub_zero] using I.data.sample_lipschitz

def flatReader (A : Reader d n) : FullLearner d n D G := fun p ↦ A p (fun _ ↦ 0)
noncomputable def meanCost (A : Reader d n) (I : Instance d D G) (s : Decomposition I) :=
  let proc := A I.publicProblem (fun x ↦ s.r x)
  ∫⁻ ω,ENNReal.ofReal (excessRisk I.publicProblem.H I.μ I.publicProblem.loss (proc.output ω)) ∂
    (proc.seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.μ)))
noncomputable def quantCost (A : Reader d n) (I : Instance d D G) (s : Decomposition I) (δ : ℝ) :=
  let proc := A I.publicProblem (fun x ↦ s.r x)
  ENNReal.ofReal (SmallStep.upperQuantile (proc.seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.μ)))
    (fun ω ↦ excessRisk I.publicProblem.H I.μ I.publicProblem.loss (proc.output ω)) δ)

theorem composite_lower (hd : 0<d) (hn : 0<n) (hD : 0<D) (hG : 0<G) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8) :
    ENNReal.ofReal (D*G/(32*sqrt n)) ≤ ⨅ A : Reader d n,⨆ (I : Instance d D G) (s : Decomposition I),meanCost A I s ∧
    ENNReal.ofReal (D*G*min 1 (sqrt (log (exp 1/δ)/n))/8) ≤
      ⨅ A : Reader d n,⨆ (I : Instance d D G) (s : Decomposition I),quantCost A I s δ := by
  have ha := sharp_affine hd hn hD hG hδ hδ'
  constructor
  · apply le_iInf;intro A
    refine (ha.1.trans (iInf_le _ (flatReader A))).trans ?_
    apply iSup_le;intro I
    exact (le_iSup (fun s : Decomposition I ↦ meanCost A I s) (zeroSplit I hG.le)).trans
      (le_iSup (fun J : Instance d D G ↦ ⨆ s : Decomposition J,meanCost A J s) I)
  · apply le_iInf;intro A
    refine (ha.2.trans (iInf_le _ (flatReader A))).trans ?_
    apply iSup_le;intro I
    exact (le_iSup (fun s : Decomposition I ↦ quantCost A I s δ) (zeroSplit I hG.le)).trans
      (le_iSup (fun J : Instance d D G ↦ ⨆ s : Decomposition J,quantCost A J s δ) I)
end LastIterate.Applications.Composite
