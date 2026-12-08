module
public import LastIterate.Cross.FirstCrossing

/-! The extracted source statement says "visit", not just first crossing.
Retain the stronger union over all eligible visits that is used in the
original bad-first-crossing proof. -/
public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real Module Cross
variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E→Z→ℝ} {η : ℝ}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ→Ω→H} {samples : ℕ→Ω→Z} {x₀ : H}

theorem FiniteSampleRun.bad_level_visits [FiniteDimensional ℝ E]
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (hconv : Convex ℝ H) (hclosed : IsClosed H) (hη : 0<η)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (hn : 0<n) {m : ℕ} (level : Fin m→ℝ) {L z : ℝ}
    (hL : 10^15*(1+(2/(η*sqrt n))^2)≤L) (hz : 10^12*(1+sqrt (finrank ℝ E))≤z) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let V := forecastValue o hη W n
    let N₀ := outerCutoff n (2/(η*sqrt n))
    P.real {w | (∃ s≤n-N₀,2*L≤V s w) ∨
      ∃ i : Fin m,∃ s<n,n-s≤N₀ ∧ V s w∈Icc (level i) (level i+2) ∧
        z≤midpointSlope o hη (n-s) (W s w)}≤
      exp (-L/10^12)+m*(4*exp (-(z^2/10^13))) := by
  intro o V N₀
  let early := {w | ∃ s≤n-N₀,2*L≤V s w}
  let late := fun i : Fin m ↦ {w | ∃ s<n,n-s≤N₀ ∧ V s w∈Icc (level i) (level i+2) ∧
      z≤midpointSlope o hη (n-s) (W s w)}
  have hE : P.real early≤exp (-L/10^12) := by
    norm_num1 at hL ⊢
    exact run.orbit_outer p hconv hclosed hη hn hdiam L hL
  have hS (i : Fin m) : P.real (late i)≤4*exp (-(z^2/10^13)) :=
    (run.orbit_steep p hconv hclosed hη hdiam (level i) z).2 hz
  have hU : P.real (⋃ i,late i)≤m*(4*exp (-(z^2/10^13))) := by
    refine (measureReal_iUnion_fintype_le (μ:=P) late).trans
      ((Finset.sum_le_sum (fun i _ ↦ hS i)).trans_eq ?_)
    simp
  have he : {w | (∃ s≤n-N₀,2*L≤V s w) ∨
      ∃ i : Fin m,∃ s<n,n-s≤N₀ ∧ V s w∈Icc (level i) (level i+2) ∧
        z≤midpointSlope o hη (n-s) (W s w)}=early∪⋃ i,late i := by
    ext w
    simp only [early,late,mem_union,mem_iUnion,mem_ofPred_eq]
  rw [he]
  exact (measureReal_union_le early _).trans (add_le_add hE hU)
end LastIterate
