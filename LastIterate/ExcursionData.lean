module

public import LastIterate.AverageExpectation
public import Mathlib.Probability.Process.Filtration

/-! The error process for a fixed risk minimizer, appendix "How far can the
trajectory move from a minimizer?". Its bound is random and proportional to
the current distance, not a domain-diameter assumption. -/

public section
namespace LastIterate
open MeasureTheory ProbabilityTheory

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure Z} {H : Set E} {loss : E → Z → ℝ}
    {η G D : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

namespace FiniteSampleRun
variable (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)

include run in
@[expose] def filtration : Filtration ℕ mΩ where
  seq := sampleHistory seed.field (fun i : Fin n ↦ mZ.comap (z i.val))
  mono' := by
    intro s t hst
    apply sup_le_sup_left
    apply iSup_mono
    intro i
    exact iSup_le fun h ↦ le_iSup_of_le (lt_of_lt_of_le h hst) le_rfl
  le' := sampleHistory_le run.seed_le fun i ↦ measurable_iff_comap_le.mp (run.observed i)

omit [NormedSpace ℝ E] in
theorem sample_measurable_succ (i : Fin n) : Measurable[run.filtration (i.val+1)] (z i.val) := by
  apply measurable_iff_comap_le.mpr
  exact le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le (Nat.lt_succ_self i.val) le_rfl))

omit [NormedSpace ℝ E] in
theorem fresh_indep (i : Fin n) : Indep (run.filtration i.val) (mZ.comap (z i.val)) P :=
  sampleHistory_indep run.seed_le (fun j ↦ measurable_iff_comap_le.mp (run.observed j))
    run.iid_independent.iIndep run.seed_independent i

end FiniteSampleRun

@[expose] noncomputable def lossNoise (H : Set E) (μ : Measure Z) (loss : E → Z → ℝ)
    (W : ℕ → Ω → H) (z : ℕ → Ω → Z) (u : H) (i : ℕ) (ω : Ω) : ℝ :=
  excessRisk H μ loss (W i ω) - (loss (W i ω) (z i ω) - loss u (z i ω))

section
variable [BorelSpace E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (p : PopulationLossOn H μ loss G) (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (hG : 0 ≤ G) (u : H)

include p hG in
theorem PopulationLossOn.measurable_feasible_excess :
    Measurable (fun v : H ↦ excessRisk H μ loss v) :=
  (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith hG).continuousOn).measurable.sub
    measurable_const

include p hG in
omit [IsProbabilityMeasure P] in
theorem FiniteSampleRun.noise_measurable (i : Fin n) :
    Measurable[run.filtration (i.val+1)] (lossNoise H μ loss W z u i.val) := by
  have hm : Measurable[run.filtration (i.val+1)] (W i.val) :=
    (run.adapted i.val i.isLt.le).mono (run.filtration.mono (Nat.le_succ _)) le_rfl
  have hz := run.sample_measurable_succ i
  exact ((p.measurable_feasible_excess hG).comp hm).sub
    ((p.joint_measurable.comp (hm.prodMk hz)).sub
      (p.joint_measurable.comp ((measurable_const (a := u)).prodMk hz)))

include p hG in
/-- Give simultaneously the two hypotheses consumed by the predictable
stopping theorem, rather than assuming a martingale oracle. -/
theorem FiniteSampleRun.noise_centered (hη : 0 ≤ η) (hmin : IsMinOn (populationRisk μ loss) H u)
    (hD : ‖(x₀ : E) - u‖ ≤ D) (i : Fin n) :
    Integrable (lossNoise H μ loss W z u i.val) P ∧
      P[lossNoise H μ loss W z u i.val | run.filtration i.val] =ᵐ[P] 0 := by
  let B := fun ω ↦ loss (W i.val ω) (z i.val ω) - loss u (z i.val ω)
  let R := fun ω ↦ excessRisk H μ loss (W i.val ω)
  have hw : Measurable[run.filtration i.val] (W i.val) := run.adapted _ i.isLt.le
  have hm := run.filtration.le i.val
  have hinc := run.observed_increment p hη hG u hmin hD i
  have hB : Integrable B P := hinc.1
  have hid : P[B | run.filtration i.val] =ᵐ[P] R := hinc.2
  have hR : Integrable R P := integrable_condExp.congr hid
  refine ⟨hR.sub hB, ?_⟩
  have hr : P[R | run.filtration i.val] = R := condExp_of_stronglyMeasurable hm
    (((p.measurable_feasible_excess hG).comp hw).stronglyMeasurable) hR
  have hh := condExp_sub hR hB (run.filtration i.val)
  rw [hr] at hh
  exact hh.trans (by filter_upwards [hid] with ω h; exact sub_eq_zero.mpr h.symm)
end

omit mΩ in
theorem PopulationLossOn.abs_noise_le [IsProbabilityMeasure μ] (p : PopulationLossOn H μ loss G)
    (u : H) (hmin : IsMinOn (populationRisk μ loss) H u) (i : ℕ) (ω : Ω) :
    |lossNoise H μ loss W z u i ω| ≤ 2*G*‖(W i ω : E) - u‖ := by
  unfold lossNoise excessRisk
  rw [optimalRisk_eq_of_min u.2 hmin]
  exact (abs_sub _ _).trans ((add_le_add (p.abs_risk_sub_le (W i ω).2 u.2)
    (p.sample_lipschitz _ (W i ω).2 _ u.2 _)).trans_eq (by ring))

omit [NormedSpace ℝ E] in
/-- The actual recursion in squared distance, on the simultaneous event. -/
theorem FiniteSampleRun.sq_dist_step (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (hη : 0 ≤ η) (u : H) (hmin : IsMinOn (populationRisk μ loss) H u) :
    ∀ᵐ ω ∂P, ∀ i < n, ‖(W (i+1) ω : E) - u‖^2 ≤
      ‖(W i ω : E) - u‖^2 + η^2*G^2 + 2*η*lossNoise H μ loss W z u i ω := by
  filter_upwards [run.steps] with ω hω
  intro i hi
  have hh := hω i hi (u:E) u.2
  have hnn := mul_nonneg hη (excessRisk_nonneg (W i ω).2 ⟨u, u.2, hmin⟩)
  unfold lossNoise
  dsimp only at hh
  linarith only [hh, hnn]

end LastIterate
