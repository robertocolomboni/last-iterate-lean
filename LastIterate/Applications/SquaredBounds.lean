module
public import LastIterate.Applications.SquaredFamily
import all LastIterate.Applications.Classical
import all LastIterate.Lower.WorstCase
/-! Both real bounded least-squares rules have the tuned last-iterate
guarantees of the classical corollary on the same public problem for every
sampling law. The confidence choice of step is allowed to depend on delta. -/
@[expose] public section
namespace LastIterate.Applications.Squared
open Set MeasureTheory Real WorstCase ClassicalSteps
variable {d n : ℕ} {L S B : ℝ} {H : Set (Ambient d)}
theorem rule_rates {K η : ℝ} (rates : ClassicalBounds d K) (hn : 0<n) (hη : 0<η)
    (hS : 0<S) (hG : 0<L*(L*S+B)) (hc : IsClosed H) (hH : Convex ℝ H) (hw : ∀ w∈H,‖w‖≤S)
    (x₀ : H) (seed : Seed) (imp : Bool) {T : H × Observations d L B → H}
    (hm : Measurable T) (hT : ∀q,RowUpdate H η imp q (T q)) :
    let D := 2*S
    let G := L*(L*S+B)
    let pub := (problem H L B x₀).publicInput
    let X := pathOf pub seed hn T
    ∀ μ : Measure (Observations d L B),∀ [IsProbabilityMeasure μ],
    let P := seed.law.prod (Measure.pi (fun _ : Fin n ↦ μ))
    let e w := excessRisk H μ sampleLoss (X n w)
    (η=D/(G*sqrt n) → (∫ w,e w ∂P)≤K*(D*G/sqrt n)) ∧
      ∀ δ : ℝ,0<δ → δ<1 → η=D/(G*sqrt (n*log (exp 1/δ))) →
        1-δ≤P.real {w | e w≤K*(D*G*min 1 (sqrt (log (exp 1/δ)/n)))} := by
  intro D G pub X
  have hD : 0<D := by dsimp [D];positivity
  have hmatch : Matches pub imp η G T := fun q f he ↦ public_step hw hη imp q (T q) (hT q) (fun v hv ↦ he ⟨v,hv⟩)
  obtain ⟨A,hA,hfix⟩ := prescribed_family (D:=D) pub seed hn hη hG.le imp hm hmatch
  intro μ _ P e
  let I := regressionInstance μ hc hH hw x₀ hG.le
  constructor
  · intro ht
    subst η
    have hb := rates.2.1 hn hD hG A hA I
    change (∫ w,excessRisk H μ sampleLoss ((A pub).path n w) ∂(A pub).seed.law.prod (Measure.pi (fun _ : Fin n ↦ μ)))≤_ at hb
    rw [hfix] at hb
    exact hb
  · intro δ hδ hδ' ht
    subst η
    have hb := rates.2.2.1 hn hD hG hδ hδ' A hA I
    change 1-δ≤((A pub).seed.law.prod (Measure.pi (fun _ : Fin n ↦ μ))).real
        {w | excessRisk H μ sampleLoss ((A pub).path n w)≤_} at hb
    rw [hfix] at hb
    exact hb

theorem squared_application (hd : 0<d) :
    ∃ K : ℝ,0<K ∧ ∀ {L S B η : ℝ},0≤L → 0<S → 0≤B → 0<L*(L*S+B) → 0<η →
      ∀ {H : Set (Ambient d)},IsClosed H → Convex ℝ H → (∀w∈H,‖w‖≤S) → ∀ (x₀:H) (imp : Bool),
      ∃ T : H × Observations d L B → H, Measurable T ∧ (∀q,RowUpdate H η imp q (T q)) ∧
        ∀ {n : ℕ} (hn : 0<n) (seed : Seed) (μ : Measure (Observations d L B)) [IsProbabilityMeasure μ],
        let D := 2*S
        let G := L*(L*S+B)
        let X := pathOf (problem H L B x₀).publicInput seed hn T
        let P := seed.law.prod (Measure.pi (fun _ : Fin n ↦ μ))
        let e w := excessRisk H μ sampleLoss (X n w)
        (η=D/(G*sqrt n) → (∫ w,e w ∂P)≤K*(D*G/sqrt n)) ∧
          ∀ δ : ℝ,0<δ → δ<1 → η=D/(G*sqrt (n*log (exp 1/δ))) →
            1-δ≤P.real {w | e w≤K*(D*G*min 1 (sqrt (log (exp 1/δ)/n)))} := by
  obtain ⟨K,hK,hc⟩ := classical_methods hd
  refine ⟨K,hK,?_⟩
  intro L S B η hL hS hB hG hη H hclosed hH hw x₀ imp
  obtain ⟨T,hm,hT⟩ := kernels hL hB hη hclosed hH hw x₀ imp
  exact ⟨T,hm,hT,fun hn seed μ _ ↦ rule_rates hc hn hη hS hG hclosed hH hw x₀ seed imp hm hT μ⟩

end LastIterate.Applications.Squared

