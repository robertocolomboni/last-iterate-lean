module
public import LastIterate.Exact.HarmonicStep
public import LastIterate.Exact.HarmonicScale
public import LastIterate.ExcursionData
/-! Conditional comparison on the actual learner filtration. Only its
true constrained argmin updates and the original IID inputs are used. -/
@[expose] public section
namespace LastIterate.Exact.EnvelopeData
open Set MeasureTheory ProbabilityTheory Refinement
noncomputable section
variable {E Ω Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {H : Set E} {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : E → Z → ℝ} {G η : ℝ} {n : ℕ} {x₀ : H} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}
    {seed : InitialInformation Ω}
variable (P : EnvelopeData H μ loss G) (hη : 0<η) (hc : Convex ℝ H)
    (run : FiniteSampleRun Q μ H loss η G n x₀ seed W z)

include run in
theorem psi_integrable (k i : ℕ) (hi : i≤n) : Integrable (fun ω ↦ P.psi hη hc k (W i ω)) Q := by
  apply Condat.potential_integrable _ _ ((run.adapted i hi).mono (run.filtration.le i) le_rfl) (w:=(x₀:E)) (R:=i*(η*G))
  filter_upwards [run.steps,run.initial] with ω hs he
  simpa only [← he] using hs.from_start hη.le P.bound_nonneg (fun j _ ↦ (W j ω).2) hi

theorem fixed_psi (k : ℕ) (x : H) :
    (∫ v,P.psi hη hc k (P.update hη x v) ∂μ)≤P.psi hη hc (k+1) x+η*G^2/(2*(2*k+1)) := by
  have h := P.fixed_drift hη hc x k
  simp_rw [P.pot_eq hη hc] at h
  rw [integral_const_mul] at h
  apply (mul_le_mul_iff_of_pos_left hη).mp
  rw [mul_add]; convert h using 1; ring

theorem harmonic_conditional
    (hex : ∀ᵐ ω ∂Q,∀ i<n,IsExactProx H (fun v ↦ loss v (z i ω)) η (W i ω:E) (W (i+1) ω:E))
    (i : Fin n) (k : ℕ) :
    Q[fun ω ↦ P.psi hη hc k (W (i.val+1) ω) | run.filtration i.val] ≤ᵐ[Q]
      fun ω ↦ P.psi hη hc (k+1) (W i.val ω)+η*G^2/(2*(2*k+1)) := by
  let F (q : Ω × Z) := P.psi hη hc k (P.update hη (W i.val q.1) q.2)
  have hW : Measurable[run.filtration i.val] (W i.val) := run.adapted i.val i.isLt.le
  have hF : Measurable[(run.filtration i.val).prod mZ] F :=
    ((Condat.potential_continuousOn (P.baseObj hη hc) _).domRestrict.measurable.comp
      (P.update_joint hη)).comp ((hW.comp measurable_fst).prodMk measurable_snd)
  have he : (fun ω ↦ P.psi hη hc k (W (i.val+1) ω))=ᵐ[Q] fun ω ↦ F (ω,z i.val ω) := by
    filter_upwards [hex] with ω h
    have hs := (h i.val i.isLt).unique ((P.obj (z i.val ω)).prox_spec hη (W i.val ω)) hη (P.obj _).convex
    exact congrArg (P.psi hη hc k) hs
  have hr := condExp_fresh_sample (run.filtration.le i.val) (run.observed i) (run.fresh_indep i) (run.law i) hF
    ((P.psi_integrable hη hc run k (i.val+1) i.isLt).congr he)
  exact ((condExp_congr_ae he).trans hr).le.trans (.of_forall (fun ω ↦ P.fixed_psi hη hc k (W i.val ω)))

end
end LastIterate.Exact.EnvelopeData
