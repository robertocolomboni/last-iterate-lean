module

public import LastIterate.Cross.ChoiceToRisk
public import LastIterate.Cross.Numerical

/-! # Tail of the last-iterate excess risk (cross:pac)
The single universal constant precedes all data, dimensions, horizons,
stepsizes and confidence parameters. See NormalizedRiskRate for the
complete pair of literal probability and expectation inequalities. -/

public section
namespace LastIterate
open MeasureTheory Set Real Signs Panel Cross
universe u v

theorem cross_pac : ∃ C : ℝ,0<C ∧ NormalizedRiskRate.{u,v} C := by
  obtain ⟨c,C,γ,Q,hc,hC,hγ,hγ',hQ,_,hpanel,_⟩ := panel_local.{u,v} 4380000 (by norm_num)
  have hQ' : 0<Q := by omega
  obtain ⟨K,hK,hcal⟩ := numerical_config hc hC.le hγ hQ'
  exact ⟨5*K,by positivity,uniform_risk_of_config hK hC.le hγ' hQ' hpanel hcal⟩

end LastIterate

