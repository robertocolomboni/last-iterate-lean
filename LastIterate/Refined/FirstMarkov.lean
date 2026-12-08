module
public import LastIterate.Refined.FirstHistory

/-! A stopped conditional energy bound is charged only where the protocol
started. This real-probability inequality is valid also at atoms of the
terminal envelope energy. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory Filter
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem first_weighted_markov {m : MeasurableSpace Ω} (hm : m≤mΩ) {A : Set Ω}
    (hA : MeasurableSet[m] A) {Y : Ω → ℝ} (hi : Integrable Y P) (hn : 0≤ᵐ[P] Y)
    (hzero : ∀w,w∉A → Y w=0) {B q : ℝ} (hq : 0<q)
    (hbound : ∀ᵐ w ∂P,w∈A → P[Y|m] w≤B) :
    P.real {w | q≤Y w}≤(B/q)*P.real A := by
  have ha := hm _ hA
  have he : A.indicator Y=Y := by
    funext w;by_cases hw : w∈A <;> simp [hw,hzero]
  have hb : P[Y | m] ≤ᵐ[P.restrict A] (fun _ ↦ B) := (ae_restrict_iff' ha).mpr hbound
  have hI := integral_mono_ae (integrable_condExp.integrableOn (s := A)) ((integrable_const B (μ := P)).integrableOn) hb
  rw [setIntegral_condExp hm hi hA,← integral_indicator ha,he,setIntegral_const] at hI
  have hmark := (mul_meas_ge_le_integral_of_nonneg hn hi q).trans hI
  change q*P.real {w | q≤Y w}≤P.real A*B at hmark
  rw [div_mul_eq_mul_div,le_div_iff₀ hq]
  linarith only [hmark]

end LastIterate.Refined
