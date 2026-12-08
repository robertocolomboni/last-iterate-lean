module

public import LastIterate.Tracking.Window
public import Mathlib.Probability.Process.Stopping

/-! The stopping-time extension is a past-measurable partition argument, not
a direct substitution of random indices in a deterministic-date bound. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- On the cells (start,lag)=(s,k) the conditional probability of a
parametrized event coincides with the fixed-event conditional probability
given F_s. The lag need only be measurable at the start. Measurability of
events at impossible index pairs is not required. -/
theorem condExp_selected_window_indicator (ℱ : Filtration ℕ mΩ) {σ K : Ω → ℕ}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (A : ℕ → ℕ → Set Ω) (valid : ℕ → ℕ → Prop)
    (hv : ∀ ω, valid (σ ω) (K ω)) (hA : ∀ s k, valid s k → MeasurableSet (A s k)) :
    P[({ω | ω ∈ A (σ ω) (K ω)}.indicator (fun _ ↦ (1:ℝ))) | hσ.measurableSpace] =ᵐ[P]
      fun ω ↦ P[(A (σ ω) (K ω)).indicator (fun _ ↦ (1:ℝ)) | ℱ (σ ω)] ω := by
  classical
  let I := {i : ℕ × ℕ // valid i.1 i.2}
  let sel := {ω | ω ∈ A (σ ω) (K ω)}
  let cell (s k : ℕ) := {ω | σ ω = s} ∩ {ω | K ω = k}
  have hs (s : ℕ) : MeasurableSet[hσ.measurableSpace] {ω | σ ω = s} := by
    simpa using hσ.measurableSet_eq_of_countable' s
  have hcell (s k) : MeasurableSet[hσ.measurableSpace] (cell s k) :=
    (hs s).inter (hK (measurableSet_singleton k))
  have he : sel = ⋃ i : I, cell i.1.1 i.1.2 ∩ A i.1.1 i.1.2 := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨(σ ω,K ω), hv ω⟩, ⟨rfl,rfl⟩, h⟩
    · intro h
      obtain ⟨i, ⟨hσi,hKi⟩, hh⟩ := mem_iUnion.mp h
      change ω ∈ A (σ ω) (K ω)
      rw [show σ ω = i.1.1 from hσi, show K ω = i.1.2 from hKi]
      exact hh
  have hsel : MeasurableSet sel := he ▸ MeasurableSet.iUnion fun i ↦
    (hσ.measurableSpace_le _ (hcell i.1.1 i.1.2)).inter (hA _ _ i.2)
  let f := sel.indicator (fun _ ↦ (1:ℝ))
  have hf : Integrable f P := (integrable_const _).indicator hsel
  have cells (i : I) : ∀ᵐ ω ∂P, ω ∈ cell i.1.1 i.1.2 →
      P[f | hσ.measurableSpace] ω = P[(A i.1.1 i.1.2).indicator (fun _ ↦ (1:ℝ)) | ℱ i.1.1] ω := by
    let s := i.1.1
    let k := i.1.2
    let g := (A s k).indicator (fun _ ↦ (1:ℝ))
    have hg : Integrable g P := (integrable_const _).indicator (hA _ _ i.2)
    have hfg : (cell s k).indicator f = (cell s k).indicator g := by
      funext ω
      by_cases hh : ω ∈ cell s k
      · rw [indicator_of_mem hh, indicator_of_mem hh]
        obtain ⟨h₁,h₂⟩ := hh
        change σ ω = s at h₁
        change K ω = k at h₂
        dsimp only [f, g]
        by_cases hx : ω ∈ A s k
        · rw [indicator_of_mem (show ω ∈ sel by simpa [sel, h₁, h₂] using hx),
            indicator_of_mem hx]
        · rw [indicator_of_notMem (show ω ∉ sel by simpa [sel, h₁, h₂] using hx),
            indicator_of_notMem hx]
      · rw [indicator_of_notMem hh, indicator_of_notMem hh]
    have hcf := condExp_indicator hf (hcell s k)
    rw [hfg] at hcf
    have hcg := condExp_indicator hg (hcell s k)
    have hstop := condExp_stopping_time_ae_eq_restrict_eq_of_countable
      (μ := P) (f := g) hσ s
    have hres : ∀ᵐ ω ∂P, σ ω = s → P[g | hσ.measurableSpace] ω = P[g | ℱ s] ω := by
      apply (ae_restrict_iff' (hσ.measurableSpace_le _ (hs s))).mp
      simpa [Filter.EventuallyEq] using hstop
    filter_upwards [hcf.symm.trans hcg, hres] with ω h₁ h₂ hh
    rw [indicator_of_mem hh, indicator_of_mem hh] at h₁
    exact h₁.trans (h₂ hh.1)
  filter_upwards [ae_all_iff.mpr cells] with ω hω
  exact hω ⟨(σ ω,K ω), hv ω⟩ ⟨rfl,rfl⟩

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η a : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem FiniteSampleRun.trackingEvent_measurable
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) (a : ℝ)
    {s k : ℕ} (hn : s+k ≤ n) : MeasurableSet (trackingEvent o hη W s k a) := by
  have hW (i) (hi : i ≤ n) : Measurable (W i) :=
    (run.adapted i hi).mono (run.filtration.le i) le_rfl
  let q (i) := fun ω ↦ o.feasibleOrbit hη i (W s ω)
  let e (j) := {ω | a*η*Real.sqrt k ≤ ‖(W (s+j) ω:E) - q j ω‖}
  have he : trackingEvent o hη W s k a = ⋃ j ∈ Finset.range (k+1), e j := by
    ext ω
    simp [trackingEvent, e, q]
  rw [he]
  apply Finset.measurableSet_biUnion
  intro j hj
  have hq := (o.feasibleOrbit_measurable hη j).comp (hW s (by omega))
  have hj' : j ≤ k := by simpa using hj
  exact measurableSet_le measurable_const
    (((measurable_subtype_coe.comp (hW (s+j) (by omega))).sub (measurable_subtype_coe.comp hq)).norm)

/-- Probability clause of Lemma `orbit:tracking` including both the bounded
stopping-time start and the positive lag known at that time. -/
theorem FiniteSampleRun.tracking_stopped_tail
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) (ha : 4 ≤ a)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ ω, 0 < K ω) (hn : ∀ ω, σ ω+K ω ≤ n) :
    P[({ω | ω ∈ trackingEvent o hη W (σ ω) (K ω) a}.indicator (fun _ ↦ (1:ℝ))) |
        hσ.measurableSpace] ≤ᵐ[P] fun _ ↦ Real.exp (-(9/512)*a^2) := by
  let valid := fun s k ↦ 0 < k ∧ s+k ≤ n
  have he := condExp_selected_window_indicator (P := P) run.filtration hσ hK
    (fun s k ↦ trackingEvent o hη W s k a) valid (fun ω ↦ ⟨hk ω, hn ω⟩)
    (fun _ _ hv ↦ run.trackingEvent_measurable o hη a hv.2)
  let I := {i : ℕ × ℕ // valid i.1 i.2}
  have hi (i : I) := run.tracking_fixed_window p o hη ha i.2.1 i.2.2
  filter_upwards [he, ae_all_iff.mpr hi] with ω hω hall
  exact hω.trans_le (hall ⟨(σ ω, K ω), hk ω, hn ω⟩)

end LastIterate
