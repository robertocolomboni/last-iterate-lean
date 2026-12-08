module
public import LastIterate.Lower.TruncatedRay
import all LastIterate.Lower.SmallStep
/-! The two explicit compact domains give the very same actual excess
variables, and therefore the same expectation/quantile lower bounds. -/
@[expose] public section
namespace LastIterate.SmallStep.TruncatedRay
open Set Real MeasureTheory ProbabilityTheory
theorem restricted_excess {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (loss : ℝ → Z → ℝ)
    {R : ℝ} (hR : 0≤R) (hmin : IsMinOn (populationRisk μ loss) ray 0) (x : ℝ) :
    excessRisk (Icc 0 R) μ loss x=excessRisk ray μ loss x := by
  have hm : IsMinOn (populationRisk μ loss) (Icc 0 R) 0 :=
    isMinOn_iff.mpr (fun v hv ↦ isMinOn_iff.mp hmin v (by simpa only [ray,mem_Ici] using hv.1))
  simp only [excessRisk,optimalRisk_eq_of_min (show (0:ℝ)∈Icc 0 R from ⟨le_rfl,hR⟩) hm,
    optimalRisk_eq_of_min (show (0:ℝ)∈ray from le_rfl) hmin]
theorem truncated_sharp {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {n : ℕ} {D G η δ : ℝ} (hn : 0<n) (hD : 0<D) (hG : 0<G) (hη : 0<η) (hδ : 0<δ) (hδ' : δ≤1/8)
    {z : ℕ → Ω₁ → Bool}
    (slow : BoundedRun P₀ (fun _ _ ↦ slowSlope n D G η) D D η n)
    (noise : BoundedRun P₁ (fun i w ↦ signedSlope G (z i w)) (n*η*G) 0 η n)
    (hz : ∀ i<n, Measurable (z i)) (hi : iIndepFun (fun i : Fin n ↦ z i.val) P₁)
    (hl : ∀ i<n,P₁.map (z i)=coin) :
    let X := fun w ↦ excessRisk (Icc 0 D) slowLaw (slowLoss (slowSlope n D G η)) (slow.W n w)
    let Y := fun w ↦ excessRisk (Icc 0 (n*η*G)) coin (signedLoss G) (noise.W n w)
    (min (D*G) (D^2/(n*η))+η*G^2)/16≤max (∫ w,X w ∂P₀) (∫ w,Y w ∂P₁) ∧
    (min (D*G) (D^2/(n*η))+η*G^2*min (n:ℝ) (log (exp 1/δ)))/40≤
      max (upperQuantile P₀ X δ) (upperQuantile P₁ Y δ) := by
  have ha : 0≤slowSlope n D G η := le_min hG.le (div_nonneg hD.le (by positivity))
  let S := toRay (G:=G) slow hη (fun _ _ ↦ by rw [abs_of_nonneg ha];exact min_le_left ..) (slow_fits slow hD.le hη hG.le)
  let N := toRay (G:=G) noise hη (fun i w ↦ by cases h : z i w <;> simp [signedSlope,abs_of_pos hG])
    (coin_fits noise hη hG.le)
  have hh := sharp_small hn hD hG hη hδ hδ' S N hz hi hl
  simp only [restricted_excess slowLaw _ hD.le (slow_minimum ha),
    restricted_excess coin _ (show (0:ℝ)≤n*η*G by positivity) (coin_minimum hG.le)]
  exact hh
end LastIterate.SmallStep.TruncatedRay
