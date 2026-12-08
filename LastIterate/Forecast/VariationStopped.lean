module

public import LastIterate.Forecast.VariationWindow

/-! Passage from deterministic forecast windows to a genuine stopping time
with its measurable terminal lag, retaining the random right hand side. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.forecast_stopped_bound
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {v : ℝ} (hv : 0 < v)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ w, 0<K w) (hn : ∀ w, σ w+K w≤n)
    (B : ℕ → ℕ → Ω → ℝ) (hB : ∀ s k, 0<k → s+k≤n → ∀ w, 0≤B s k w)
    (hfixed : ∀ s k, 0<k → s+k≤n →
      P[fun w ↦ (forecastVariation o hη W n s (n-s-k) w)^v | run.filtration s] ≤ᵐ[P]
        fun w ↦ (B s k w)^v) :
    ∀ᵐ w ∂P, (P[fun a ↦ (forecastVariation o hη W n (σ a) (n-σ a-K a) a)^v |
      hσ.measurableSpace] w)^(v⁻¹) ≤ B (σ w) (K w) w := by
  let valid := fun s k ↦ 0<k ∧ s+k≤n
  let I := {i : ℕ × ℕ // valid i.1 i.2}
  let A := fun s k ↦ forecastVariation o hη W n s (n-s-k)
  let f := fun s k w ↦ (A s k w)^v
  have hfixedM s k (hh : valid s k) : Measurable (A s k) :=
    run.forecastVariation_measurable p o hη n (by have := hh.2;omega)
  have hσm (s : ℕ) : MeasurableSet {w | σ w=s} := hσ.measurableSpace_le _ (by
    simpa using hσ.measurableSet_eq_of_countable' s)
  have hKm := hK.mono hσ.measurableSpace_le le_rfl
  have hsel : Measurable (fun w ↦ A (σ w) (K w) w) := by
    intro t ht
    have he : (fun w ↦ A (σ w) (K w) w) ⁻¹' t =
        ⋃ i : I, {w | σ w=i.1.1} ∩ K ⁻¹' {i.1.2} ∩ A i.1.1 i.1.2 ⁻¹' t := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.mpr ⟨⟨(σ w,K w),hk w,hn w⟩,⟨rfl,rfl⟩,hw⟩
      · intro hw
        obtain ⟨i,⟨h₁,h₂⟩,hh⟩ := mem_iUnion.mp hw
        change A (σ w) (K w) w ∈ t
        rwa [show σ w=i.1.1 from h₁,show K w=i.1.2 from h₂]
    rw [he]
    exact MeasurableSet.iUnion fun i ↦ ((hσm _).inter (hKm (measurableSet_singleton _))).inter
      (hfixedM _ _ i.2 ht)
  have hcap := run.forecastVariation_cap p o hη
  have h₀ s k w : 0 ≤ A s k w := forecastVariation_nonneg o hη W _ _ _ _
  have hI s k (hh : valid s k) : Integrable (f s k) P :=
    integrable_bounded_rpow (hfixedM _ _ hh) (h₀ s k) (hcap.mono fun _ hw ↦
      hw s (n-s-k) (by have := hh.2;omega)) hv.le
  have hIsel : Integrable (fun w ↦ f (σ w) (K w) w) P :=
    integrable_bounded_rpow hsel (fun w ↦ h₀ (σ w) (K w) w) (hcap.mono fun w hw ↦
      hw (σ w) (n-σ w-K w) (by have := hn w;omega)) hv.le
  have he := condExp_selected_window run.filtration hσ hK f valid (fun w ↦ ⟨hk w,hn w⟩) hI hIsel
  have hi (i : I) := hfixed i.1.1 i.1.2 i.2.1 i.2.2
  have hp : ∀ᵐ w ∂P, 0 ≤ P[fun a ↦ f (σ a) (K a) a | hσ.measurableSpace] w :=
    condExp_nonneg (Filter.Eventually.of_forall (fun w ↦ rpow_nonneg (h₀ _ _ w) v))
  filter_upwards [he,ae_all_iff.mpr hi,hp] with w h₁ h₂ h₃
  exact (rpow_inv_le_iff_of_pos h₃ (hB _ _ (hk w) (hn w) w) hv).mpr
    (h₁.trans_le (h₂ ⟨(σ w,K w),hk w,hn w⟩))

/-- The complete residual version of the manuscript's variation lemma. -/
theorem FiniteSampleRun.variation_residual_stopped
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {v : ℝ} (hv : 2 ≤ v)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ w, 0<K w) (hn : ∀ w, σ w+K w≤n) :
    ∀ᵐ w ∂P, (P[fun a ↦ (forecastVariation o hη W n (σ a) (n-σ a-K a) a)^v |
      hσ.measurableSpace] w)^(v⁻¹) ≤
        5000000000*(1+log (((n-σ w:ℕ):ℝ)/K w)+v+sqrt v*scaledResidual o η (n-σ w) (W (σ w) w)) := by
  apply run.forecast_stopped_bound p o hη (by linarith : 0<v) σ K hσ hK hk hn
    (fun s k w ↦ 5000000000*(1+log (((n-s:ℕ):ℝ)/k)+v+sqrt v*scaledResidual o η (n-s) (W s w)))
  · intro s k h₁ h₂ w
    have hkn : k≤n-s := by omega
    have hl := log_nonneg ((one_le_div (Nat.cast_pos.mpr h₁)).mpr (Nat.cast_le.mpr hkn) :
      1≤((n-s:ℕ):ℝ)/k)
    have hR : 0 ≤ scaledResidual o η (n-s) (W s w) := by
      dsimp [scaledResidual]
      rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr (h₁.trans_le hkn)) hη)]
      positivity
    positivity
  · intro s k h₁ h₂
    have hh := run.variation_residual_window p o hη h₁ (show k≤n-s by omega) (s := s) (by omega) hv
    rwa [Nat.add_sub_of_le (show s≤n by omega)] at hh

end LastIterate
