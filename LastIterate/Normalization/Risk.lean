module

public import LastIterate.Normalization.Coordinates

/-! The normalized population risk is the actual centered risk divided
by rG. Its true infimum transforms by exactly the same affine rule. -/

public section
namespace LastIterate.Normalization
open Set Real MeasureTheory
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Z] {H : Set E} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ}
    {r G η : ℝ}

theorem scaled_population_risk (p : PopulationLossOn H μ loss G) (e : H) {x : E} (hx : x∈domain H e r) :
    populationRisk μ (scaledLoss loss e r G) x=(populationRisk μ loss (push e r x)-populationRisk μ loss e)/(r*G) := by
  change (∫ z,(loss (push (e:E) r x) z-loss e z)/(r*G) ∂μ)=_
  rw [integral_div,integral_sub (p.integrable hx) (p.integrable e.2)]
  rfl

theorem scaled_optimum [ProperSpace E] (p : PopulationLossOn H μ loss G) (e : H) (hr : 0<r) (hG : 0<G)
    (hc : IsClosed H) (hb : Bornology.IsBounded H) :
    optimalRisk (domain H e r) μ (scaledLoss loss e r G)=
      (optimalRisk H μ loss-populationRisk μ loss e)/(r*G) := by
  have hk := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc,hb⟩
  obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn ⟨e,e.2⟩ (p.lipschitzOnWith hG.le).continuousOn
  let u' := pullPoint (e:E) hr (⟨u,hu⟩ : H)
  have hpe : push (e:E) r u'=u := push_pull _ hr _
  have hz := scaled_population_risk p e u'.2
  rw [hpe] at hz
  have hmin' : IsMinOn (populationRisk μ (scaledLoss loss e r G)) (domain H e r) u' := by
    apply isMinOn_iff.mpr
    intro y hy
    rw [hz,scaled_population_risk p e hy]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (isMinOn_iff.mp hmin (push (e:E) r y) hy) _) (mul_pos hr hG).le
  rw [optimalRisk_eq_of_min u'.2 hmin',optimalRisk_eq_of_min hu hmin,hz]

theorem scaled_excess [ProperSpace E] (p : PopulationLossOn H μ loss G) (e : H) (hr : 0<r) (hG : 0<G)
    (hc : IsClosed H) (hb : Bornology.IsBounded H) (x : H) :
    excessRisk (domain H e r) μ (scaledLoss loss e r G) (pullPoint (e:E) hr x)=excessRisk H μ loss x/(r*G) := by
  rw [excessRisk,scaled_population_risk p e (pullPoint (e:E) hr x).2,scaled_optimum p e hr hG hc hb]
  change (populationRisk μ loss (push (e:E) r (pull (e:E) r x))-_)/(r*G)-_ = _
  rw [push_pull _ hr]
  unfold excessRisk
  ring

theorem terminal_units [ProperSpace E] (p : PopulationLossOn H μ loss G) (e : H) (hr : 0<r) (hG : 0<G)
    (hc : IsClosed H) (hb : Bornology.IsBounded H) (x : H) :
    excessRisk (domain H e r) μ (scaledLoss loss e r G) (pullPoint (e:E) hr x)/(η*G/r)=
      excessRisk H μ loss x/(η*G^2) := by
  rw [scaled_excess p e hr hG hc hb]
  by_cases he : η=0
  · simp [he]
  · field_simp

theorem tracking_units (B η G : ℝ) (n : ℕ) (hB : 0<B) :
    2/((η*G/(B/2))*sqrt n)=B/(η*G*sqrt n) := by
  rw [div_mul_eq_mul_div,div_div_eq_mul_div]
  field_simp

end LastIterate.Normalization

