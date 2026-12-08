module

public import LastIterate.Normalization.Coordinates

/-! The very same learner in normalized coordinates, with unchanged
seed, observations, sample law, histories, and horizon. -/

public section
namespace LastIterate.Normalization
open Set Real MeasureTheory
variable {E Ω Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Z} {P : Measure Ω} {loss : E → Z → ℝ}
    {H : Set E} {η G r : ℝ} {n : ℕ} {x₀ : H} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z}

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_pull_sub (e : E) (hr : 0<r) (x y : E) :
    ‖pull e r x-y‖=‖x-push e r y‖/r := by
  apply (eq_div_iff hr.ne').mpr
  rw [mul_comm,← norm_push_sub e hr,push_pull e hr]

theorem scaled_run (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (hr : 0<r) (hG : 0<G) :
    FiniteSampleRun P μ (domain H x₀ r) (scaledLoss loss x₀ r G) (η*G/r) 1 n
      (pullPoint (x₀:E) hr x₀) seed (fun i ↦ pullPoint (x₀:E) hr ∘ W i) samples := by
  refine ⟨run.seed_le,run.observed,run.iid_independent,run.law,run.seed_independent,
    run.initial.mono (fun w hh ↦ congrArg (pullPoint (x₀:E) hr) hh),?_,?_⟩
  · intro i hi
    have hm : Measurable (pullPoint (H := H) (x₀:E) hr) :=
      ((pull_continuous (x₀:E) r).comp continuous_subtype_val).measurable.subtype_mk
    exact hm.comp (run.adapted i hi)
  · filter_upwards [run.steps] with w hw
    intro i hi y hy
    have hs := hw i hi (push (x₀:E) r y) hy
    change 2*(η*G/r)*((loss (push (x₀:E) r (pull (x₀:E) r (W i w))) (samples i w)-loss x₀ (samples i w))/(r*G)-
      (loss (push (x₀:E) r y) (samples i w)-loss x₀ (samples i w))/(r*G)) ≤
      ‖pull (x₀:E) r (W i w)-y‖^2-‖pull (x₀:E) r (W (i+1) w)-y‖^2+(η*G/r)^2*1^2
    rw [push_pull _ hr,norm_pull_sub _ hr,norm_pull_sub _ hr]
    have h := mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (sq_nonneg r))
    field_simp [hr.ne',hG.ne'] at h ⊢
    nlinarith only [h]

end LastIterate.Normalization

