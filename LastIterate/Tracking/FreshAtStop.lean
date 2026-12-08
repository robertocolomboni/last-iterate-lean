module

public import LastIterate.Tracking.Stopped

/-! Future data at a bounded stopping time in the paper's finite i.i.d.
experiment. A nonnegative lag may be chosen measurably at the start, provided
the selected sample still lies within the observed horizon. -/

public section
namespace LastIterate
open Set MeasureTheory ProbabilityTheory

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} {H : Set E} {loss : E → Z → ℝ} {η G : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- Conditional law on *every* measurable sample event, including the next
observation (lag zero). The finite sample is indexed from zero. No topology
on Z, conditional kernel, or independence of an extra noise process is needed. -/
theorem FiniteSampleRun.fresh_sample_at_stop
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) (σ K : Ω → ℕ)
    (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hn : ∀ ω, σ ω+K ω < n)
    (t : Set Z) (ht : MeasurableSet t) :
    P[({ω | z (σ ω+K ω) ω ∈ t}.indicator (fun _ ↦ (1:ℝ))) | hσ.measurableSpace]
      =ᵐ[P] fun _ ↦ μ.real t := by
  let A (s k : ℕ) := z (s+k) ⁻¹' t
  let f := t.indicator (fun _ ↦ (1:ℝ))
  have hf : Measurable f := measurable_const.indicator ht
  have hfixed (s k : ℕ) (hsk : s+k < n) :
      P[(A s k).indicator (fun _ ↦ (1:ℝ)) | run.filtration s] =ᵐ[P] fun _ ↦ μ.real t := by
    let i : Fin n := ⟨s+k,hsk⟩
    have hi : Indep (run.filtration s) (mZ.comap (z (s+k))) P := by
      apply (Indep_iff _ _ _).mpr
      intro B C hB hC
      exact (Indep_iff _ _ _).mp (run.fresh_indep i) B C
        (run.filtration.mono (Nat.le_add_right s k) _ hB) hC
    let F : Ω × Z → ℝ := fun q ↦ f q.2
    have hF : Measurable[(run.filtration s).prod mZ] F := hf.comp measurable_snd
    have hcomp : (fun ω ↦ F (ω,z (s+k) ω)) = (A s k).indicator (fun _ ↦ (1:ℝ)) := by
      funext ω
      by_cases hh : z (s+k) ω ∈ t <;> simp [A,F,f,hh]
    have he := condExp_fresh_sample (run.filtration.le s) (run.observed i) hi (run.law i) hF
      (hcomp ▸ (integrable_const (1:ℝ)).indicator ((run.observed i) ht))
    rw [hcomp] at he
    simpa [F,f,integral_indicator ht] using he
  have he := condExp_selected_window_indicator (P := P) run.filtration hσ hK A
    (fun s k ↦ s+k<n) hn (fun s k h ↦ ((run.observed ⟨s+k,h⟩) ht))
  have hh := ae_all_iff.mpr (fun s ↦ ae_all_iff.mpr (fun k ↦ ae_all_iff.mpr (hfixed s k)))
  filter_upwards [he, hh] with ω hω hfixedω
  exact hω.trans (hfixedω (σ ω) (K ω) (hn ω))

end LastIterate
