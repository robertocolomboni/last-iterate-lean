module
public import LastIterate.Tracking.FreshAtStop
public import LastIterate.Panel.LocalHistory
/-! The entire fresh tuple, conditionally on a bounded stopping time.
A lag fixed from the stopping history is allowed; coordinates are not
merely asserted to be individually independent of the past. -/
@[expose] public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η G : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
omit [IsProbabilityMeasure μ] in
theorem FiniteSampleRun.fresh_tuple_at_stop (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w:WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) {j : ℕ} (hn : ∀ w,σ w+K w+j≤n)
    (T : Set (Fin j → Z)) (hT : MeasurableSet T) :
    P[({w | (fun i : Fin j ↦ z (σ w+K w+i.val) w)∈T}.indicator (fun _ ↦ (1:ℝ)))|hσ.measurableSpace]
        =ᵐ[P] fun _ ↦ (Measure.pi (fun _ : Fin j ↦ μ)).real T := by
  let S s k (w : Ω) := fun i : Fin j ↦ z (s+k+i.val) w
  let A s k := S s k ⁻¹' T
  let ν := Measure.pi (fun _ : Fin j ↦ μ)
  have fixed (s k : ℕ) (hh : s+k+j≤n) :
      MeasurableSet (A s k) ∧ P[(A s k).indicator (fun _ ↦ (1:ℝ))|run.filtration s] =ᵐ[P] fun _ ↦ ν.real T := by
    obtain ⟨hm,hi,hl⟩ := run.fresh_block hh
    have hind := indep_of_indep_of_le hi (run.filtration.mono (Nat.le_add_right s k)) le_rfl
    let f := T.indicator (fun _ ↦ (1:ℝ))
    have hf : Measurable f := measurable_const.indicator hT
    let F : Ω × (Fin j → Z) → ℝ := fun q ↦ f q.2
    have hF : Measurable[(run.filtration s).prod inferInstance] F := hf.comp measurable_snd
    have hEq : (fun w ↦ F (w,S s k w))=(A s k).indicator (fun _ ↦ (1:ℝ)) := by
      funext w;by_cases hw : S s k w∈T <;> simp [A,F,f,hw]
    have he := condExp_fresh_sample (run.filtration.le s) hm hind hl hF (hEq ▸ (integrable_const (1:ℝ)).indicator (hm hT))
    rw [hEq] at he
    exact ⟨hm hT,by simpa [ν,F,f,integral_indicator hT] using he⟩
  have he := condExp_selected_window_indicator (P:=P) run.filtration hσ hK A (fun s k ↦ s+k+j≤n) hn
    (fun s k hh ↦ (fixed s k hh).1)
  have hf := ae_all_iff.mpr (fun s ↦ ae_all_iff.mpr (fun k ↦ ae_all_iff.mpr (fun h ↦ (fixed s k h).2)))
  filter_upwards [he,hf] with w h₁ h₂
  exact h₁.trans (h₂ (σ w) (K w) (hn w))
end LastIterate
