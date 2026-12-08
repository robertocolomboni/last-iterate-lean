module
public import LastIterate.Moments.Trajectory
public import Mathlib.MeasureTheory.Integral.Prod
import all LastIterate.PopulationRisk

/-! Expected comparison against an actual random, past-measurable feasible
point. All required integrability follows from second moments. -/
public section
namespace LastIterate.Moments
open MeasureTheory Set ProbabilityTheory Filter
variable {Ω Z E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {L : Z → ℝ}

noncomputable abbrev energy (P : Measure Ω) (x u : Ω → H) :=
  ∫ ω, ‖(x ω:E)-u ω‖^2 ∂P

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure P] in
theorem integrable_energy {x u : Ω → H}
    (hx : MemLp (fun ω ↦ (x ω:E)) 2 P) (hu : MemLp (fun ω ↦ (u ω:E)) 2 P) :
    Integrable (fun ω ↦ ‖(x ω:E)-u ω‖^2) P :=
  (memLp_two_iff_integrable_sq (hx.sub hu).norm.aestronglyMeasurable).mp (hx.sub hu).norm

namespace SampleObjective
variable (l : SampleObjective H μ loss L)
include l

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem risk_integrable {x : Ω → H} (hm : Measurable x) (hx : MemLp (fun ω ↦ (x ω:E)) 2 P) :
    Integrable (fun ω ↦ populationRisk μ loss (x ω)) P := by
  obtain ⟨v,hv,_⟩ := l.anchor
  let u : H := ⟨v,hv⟩
  have hd := (hx.sub (memLp_const (μ := P) (p := 2) v)).norm.integrable (by norm_num)
  have hmeas : Measurable (fun x : H ↦ populationRisk μ loss x) := l.joint.stronglyMeasurable.integral_prod_right.measurable
  apply ((integrable_const (μ := P) |populationRisk μ loss u|).add (hd.const_mul (∫ z,L z ∂μ))).mono'
    (hmeas.comp hm).aestronglyMeasurable
  refine .of_forall (fun ω ↦ (norm_le_norm_add_norm_sub' _ (populationRisk μ loss u)).trans (add_le_add le_rfl ?_))
  change |(∫ z,loss (x ω) z ∂μ)-(∫ z,loss u z ∂μ)|≤(∫ z,L z ∂μ)*‖(x ω:E)-v‖
  rw [← integral_sub (l.integrable_at _) (l.integrable_at _),← integral_mul_const]
  exact abs_integral_le_integral_abs.trans (integral_mono ((l.integrable_at _).sub (l.integrable_at _)).abs
    ((l.second.integrable (by norm_num)).mul_const _) (l.gap _ _))

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem observed_integrable {x u : Ω → H} {s : Ω → Z} (hx : Measurable x) (hu : Measurable u)
    (hs : Measurable s) (hL : MemLp (fun ω ↦ L (s ω)) 2 P)
    (hx2 : MemLp (fun ω ↦ (x ω:E)) 2 P) (hu2 : MemLp (fun ω ↦ (u ω:E)) 2 P) :
    Integrable (fun ω ↦ loss (x ω) (s ω)-loss (u ω) (s ω)) P :=
  (hL.integrable_mul (hx2.sub hu2).norm).mono' ((l.joint.comp (hx.prodMk hs)).sub
    (l.joint.comp (hu.prodMk hs))).aestronglyMeasurable (.of_forall fun ω ↦ l.gap (x ω) (u ω) (s ω))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem observed_mean (hm : m≤mΩ) {x u : Ω → H} {s : Ω → Z}
    (hx : Measurable[m] x) (hu : Measurable[m] u) (hs : Measurable s)
    (hi : Indep m (mZ.comap s) P) (hlaw : P.map s=μ)
    (hint : Integrable (fun ω ↦ loss (x ω) (s ω)-loss (u ω) (s ω)) P) :
    (∫ ω,loss (x ω) (s ω)-loss (u ω) (s ω) ∂P)=
      ∫ ω,populationRisk μ loss (x ω)-populationRisk μ loss (u ω) ∂P := by
  let F (q : Ω × Z) := loss (x q.1) q.2-loss (u q.1) q.2
  have hF : Measurable[m.prod mZ] F := (l.joint.comp ((hx.comp measurable_fst).prodMk measurable_snd)).sub
    (l.joint.comp ((hu.comp measurable_fst).prodMk measurable_snd))
  have h := condExp_fresh_sample hm hs hi hlaw hF hint
  refine (integral_condExp hm).symm.trans ((integral_congr_ae h).trans ?_)
  apply integral_congr_ae
  exact .of_forall (fun ω ↦ integral_sub (l.integrable_at (x ω)) (l.integrable_at (u ω)))

end SampleObjective
namespace Trajectory
variable {η M : ℝ} {n : ℕ} {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : Fin n → Ω → Z}
variable (r : Trajectory P μ H loss L η n x₀ seed W z) (l : SampleObjective H μ loss L)
include r l

theorem expected_step (hη : 0<η) (hM : (∫ z,L z^2 ∂μ)≤M^2) (i : Fin n)
    {u : Ω → H} (hu : Measurable[r.history i.val] u) (hu2 : MemLp (fun ω ↦ (u ω:E)) 2 P) :
    2*η*((∫ ω,populationRisk μ loss (W i.val ω) ∂P)-(∫ ω,populationRisk μ loss (u ω) ∂P)) ≤
      energy P (W i.val) u-energy P (W (i.val+1)) u+η^2*M^2 := by
  have hxm := r.meas i.isLt.le
  have hum := hu.mono (r.hist_le _) le_rfl
  have hx := r.state_L2 l hη _ i.isLt.le
  have hnext := r.state_L2 l hη (i.val+1) (by omega)
  have hZ := r.sample_L2 l i
  have hi := l.observed_integrable hxm hum (r.observed i) hZ hx hu2
  have he := l.observed_mean (r.hist_le _) (r.adapted _ i.isLt.le) hu (r.observed i) (r.fresh i) (r.law i) hi
  rw [integral_sub (l.risk_integrable hxm hx) (l.risk_integrable hum hu2)] at he
  have hsq := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mp hZ
  have hint := integral_mono_ae (hi.const_mul (2*η)) (((integrable_energy hx hu2).sub
    (integrable_energy hnext hu2)).add (hsq.const_mul (η^2))) ((r.step_bound hη i).mono (fun ω h ↦ h (u ω)))
  simp only [Pi.add_apply,Pi.sub_apply,integral_const_mul,he] at hint
  have his : Integrable (fun ω ↦ ‖(W i.val ω:E)-u ω‖^2-‖(W (i.val+1) ω:E)-u ω‖^2) P :=
    (integrable_energy hx hu2).sub (integrable_energy hnext hu2)
  rw [integral_add his (hsq.const_mul (η^2)),
    integral_sub (integrable_energy hx hu2) (integrable_energy hnext hu2),integral_const_mul] at hint
  have hh : (∫ ω,L (z i ω)^2 ∂P) = ∫ a,L a^2 ∂μ := by
    rw [← r.law i,integral_map (r.observed i).aemeasurable ((l.measurable.pow_const 2).aestronglyMeasurable)]
  rw [hh] at hint
  exact hint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM (sq_nonneg η)))

end Trajectory
end LastIterate.Moments
