module
public import LastIterate.Applications.SquaredBounds
import all LastIterate.Applications.Classical
import all LastIterate.Lower.WorstCase
/-! Arbitrary positive constant step and actual initial-radius parameter;
the tuned-rate wrapper does not transfer statistical lower bounds to
each particular least-squares law. -/
@[expose] public section
namespace LastIterate.Applications.Squared
open Set MeasureTheory Real WorstCase ClassicalSteps
variable {d n : ℕ} {L S B D η : ℝ} {H : Set (Ambient d)}

theorem fixed_rule_rates (hd : 0<d) : ∃ K : ℝ,0<K ∧ ∀ {n : ℕ} (hn : 0<n)
    {L S B D η : ℝ} (_ : 0<D) (_ : 0<η) (_ : 0<L*(L*S+B))
    {H : Set (Ambient d)} (_ : IsClosed H) (_ : Convex ℝ H) (_ : ∀ w∈H,‖w‖≤S)
    (x₀ : H) (seed : Seed) (imp : Bool) {T : H × Observations d L B → H}
    (_ : Measurable T) (_ : ∀q,RowUpdate H η imp q (T q)) (μ : Measure (Observations d L B))
    [IsProbabilityMeasure μ],Metric.infDist (x₀:Ambient d) (riskMinimizers H μ sampleLoss)≤D →
    let G := L*(L*S+B)
    let X := pathOf (problem H L B x₀).publicInput seed hn T
    let P := seed.law.prod (Measure.pi (fun _ : Fin n ↦ μ))
    let e w := excessRisk H μ sampleLoss (X n w)
    (∫ w,e w ∂P)≤K*meanRate n D G η ∧
      ∀δ : ℝ,0<δ → δ≤1/8 → SmallStep.upperQuantile P e δ≤K*quantRate n D G η δ := by
  obtain ⟨K,hK,hc⟩ := classical_methods hd
  refine ⟨K,hK,?_⟩
  intro n hn L S B D η hD hη hG H hclosed hH hw x₀ seed imp T hm hT μ _ hdist G X P e
  let pub := (problem H L B x₀).publicInput
  have hmatch : Matches pub imp η G T := fun q f he ↦ public_step hw hη imp q (T q) (hT q) (fun v hv ↦ he ⟨v,hv⟩)
  obtain ⟨A,hA,hfix⟩ := prescribed_family (D:=D) pub seed hn hη hG.le imp hm hmatch
  let J := regressionInstance μ hclosed hH hw x₀ hG.le
  let I : Instance d D G := ⟨J.publicProblem, μ,‹IsProbabilityMeasure μ›,J.data,J.closed,J.convex,J.attained,hdist⟩
  obtain ⟨_,hmean,hquant⟩ := hc.2.2.2.1 hn hD hG hη A hA
  have hb {δ : ℝ} (hδ : 0≤δ) := bounded_performance (classical_admissible hη hA) hη.le hG.le hD.le hδ
  constructor
  · have h := (le_csSup (hb (δ:=0) le_rfl).1 (mem_range_self I)).trans hmean
    change (∫ w,excessRisk H μ sampleLoss ((A pub).path n w) ∂(A pub).seed.law.prod (Measure.pi (fun _ : Fin n ↦ μ)))≤_ at h
    rw [hfix] at h;exact h
  · intro δ hδ hδ'
    have h := (le_csSup (hb hδ.le).2 (mem_range_self I)).trans (hquant δ hδ hδ').2
    change SmallStep.upperQuantile ((A pub).seed.law.prod (Measure.pi (fun _ : Fin n ↦ μ)))
      (fun w ↦ excessRisk H μ sampleLoss ((A pub).path n w)) δ≤_ at h
    rw [hfix] at h;exact h

theorem degenerate_gap {L S B : ℝ} (μ : Measure (Observations d L B)) [IsProbabilityMeasure μ]
    {H : Set (Ambient d)} (hH : Convex ℝ H) (hw : ∀ w∈H,‖w‖≤S) (w : H)
    (hzero : S=0 ∨ L*(L*S+B)=0) : excessRisk H μ sampleLoss w=0 := by
  have hp := population μ hH hw w
  have he (v : Ambient d) (hv : v∈H) : populationRisk μ sampleLoss w=populationRisk μ sampleLoss v := by
    rcases hzero with hh|hh
    · have hw₀ := norm_le_zero_iff.mp ((hw _ w.2).trans_eq hh)
      have hv₀ := norm_le_zero_iff.mp ((hw v hv).trans_eq hh)
      rw [hw₀,hv₀]
    · have h := hp.abs_risk_sub_le w.2 hv
      rw [hh,zero_mul] at h;exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have hmin : IsMinOn (populationRisk μ sampleLoss) H w :=
    isMinOn_iff.mpr (fun v hv ↦ (he v hv).le)
  rw [excessRisk,optimalRisk_eq_of_min w.2 hmin,sub_self]

end LastIterate.Applications.Squared

