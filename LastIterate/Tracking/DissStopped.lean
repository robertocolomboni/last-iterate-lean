module

public import LastIterate.Tracking.DissWindow

/-! Transfer the dissipation estimate to the stopped sigma-algebra. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Locality of conditional expectation for integrable scalar fields selected
by a start and a start-measurable lag. -/
theorem condExp_selected_window (ℱ : Filtration ℕ mΩ) {σ K : Ω → ℕ}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (f : ℕ → ℕ → Ω → ℝ) (valid : ℕ → ℕ → Prop)
    (hv : ∀ ω, valid (σ ω) (K ω)) (hint : ∀ s k, valid s k → Integrable (f s k) P)
    (hsel : Integrable (fun ω ↦ f (σ ω) (K ω) ω) P) :
    P[fun ω ↦ f (σ ω) (K ω) ω | hσ.measurableSpace] =ᵐ[P]
      fun ω ↦ P[f (σ ω) (K ω) | ℱ (σ ω)] ω := by
  classical
  let I := {i : ℕ × ℕ // valid i.1 i.2}
  let g := fun ω ↦ f (σ ω) (K ω) ω
  let cell (s k : ℕ) := {ω | σ ω = s} ∩ {ω | K ω = k}
  have hs (s : ℕ) : MeasurableSet[hσ.measurableSpace] {ω | σ ω = s} := by
    simpa using hσ.measurableSet_eq_of_countable' s
  have hcell (s k) : MeasurableSet[hσ.measurableSpace] (cell s k) :=
    (hs s).inter (hK (measurableSet_singleton k))
  have cells (i : I) : ∀ᵐ ω ∂P, ω ∈ cell i.1.1 i.1.2 →
      P[g | hσ.measurableSpace] ω = P[f i.1.1 i.1.2 | ℱ i.1.1] ω := by
    let s := i.1.1
    let k := i.1.2
    have hfg : (cell s k).indicator g = (cell s k).indicator (f s k) := by
      funext ω
      by_cases hh : ω ∈ cell s k
      · rw [indicator_of_mem hh,indicator_of_mem hh]
        change f (σ ω) (K ω) ω = _
        rw [show σ ω = s from hh.1,show K ω = k from hh.2]
      · rw [indicator_of_notMem hh,indicator_of_notMem hh]
    have hcf := condExp_indicator hsel (hcell s k)
    change P[(cell s k).indicator g | hσ.measurableSpace] =ᵐ[P] _ at hcf
    rw [hfg] at hcf
    have hcg := condExp_indicator (hint _ _ i.2) (hcell s k)
    have hstop := condExp_stopping_time_ae_eq_restrict_eq_of_countable
      (μ := P) (f := f s k) hσ s
    have hres : ∀ᵐ ω ∂P, σ ω = s →
        P[f s k | hσ.measurableSpace] ω = P[f s k | ℱ s] ω := by
      apply (ae_restrict_iff' (hσ.measurableSpace_le _ (hs s))).mp
      simpa [Filter.EventuallyEq] using hstop
    filter_upwards [hcf.symm.trans hcg,hres] with ω h₁ h₂ hh
    rw [indicator_of_mem hh,indicator_of_mem hh] at h₁
    exact h₁.trans (h₂ hh.1)
  filter_upwards [ae_all_iff.mpr cells] with ω hall
  exact hall ⟨(σ ω,K ω),hv ω⟩ ⟨rfl,rfl⟩

theorem measurable_selected_lag {K : Ω → ℕ} (hK : Measurable K) (f : ℕ → Ω → ℝ)
    (valid : ℕ → Prop) (hv : ∀ ω, valid (K ω)) (hf : ∀ k, valid k → Measurable (f k)) :
    Measurable (fun ω ↦ f (K ω) ω) := by
  intro t ht
  let I := {i : ℕ // valid i}
  have he : (fun ω ↦ f (K ω) ω) ⁻¹' t = ⋃ i : I, K ⁻¹' {i.1} ∩ (f i.1) ⁻¹' t := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨K ω,hv ω⟩,rfl,h⟩
    · intro h
      obtain ⟨i,h₁,h₂⟩ := mem_iUnion.mp h
      change f (K ω) ω ∈ t
      rw [show K ω = i.1 from h₁]
      exact h₂
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ (hK (measurableSet_singleton _)).inter (hf _ i.2 ht)

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- Stopped dissipation estimate for the maximum of both residuals and
the path motion. The residual on the right remains random and known at σ. -/
theorem FiniteSampleRun.diss_stopped_moment
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {v : ℝ} (hv : 2 ≤ v)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ ω, 0 < K ω) (hn : ∀ ω, σ ω+K ω ≤ n) :
    ∀ᵐ ω ∂P, (P[fun w ↦ (dissSize o η W (n-K w) (K w) w)^v | hσ.measurableSpace] ω)^(v⁻¹) ≤
      7600*η*sqrt (K ω)*(sqrt v + ((K ω:ℝ)/(n-σ ω:ℕ))^lookBeta *
        scaledResidual o η (n-σ ω) (W (σ ω) ω)) := by
  let valid := fun s k ↦ 0 < k ∧ s+k ≤ n
  let good := fun k ↦ 0 < k ∧ k ≤ n
  let A := fun k ↦ dissSize o η W (n-k) k
  let f := fun (_ : ℕ) k ω ↦ (A k ω)^v
  have hg (ω) : good (K ω) := ⟨hk ω, by have := hn ω; omega⟩
  have hA (k) (hh : good k) : Measurable (A k) :=
    run.dissSize_measurable o hη hh.1 (by obtain ⟨_,h⟩ := hh; omega)
  have hmeas := measurable_selected_lag (hK.mono hσ.measurableSpace_le le_rfl) A good hg hA
  have h₀ k (hh : 0 < k) ω : 0 ≤ A k ω := dissSize_nonneg o hη W (n-k) hh ω
  have hcap := run.dissSize_cap p o hη
  have H (s k) (hh : valid s k) : Integrable (f s k) P := by
    obtain ⟨hk',hsk⟩ := hh
    apply integrable_bounded_rpow (M := 6*n*η) (hA k ⟨hk',by omega⟩) (h₀ _ hk') _ (by linarith)
    filter_upwards [hcap] with ω hω
    exact hω (n-k) k hk' (by omega)
  have Hsel : Integrable (fun ω ↦ f (σ ω) (K ω) ω) P := by
    apply integrable_bounded_rpow (M := 6*n*η) hmeas (fun ω ↦ h₀ _ (hk ω) ω) _ (by linarith)
    filter_upwards [hcap] with ω hω
    exact hω (n-K ω) (K ω) (hk ω) (by have := hn ω; omega)
  have he := condExp_selected_window run.filtration hσ hK f valid (fun ω ↦ ⟨hk ω,hn ω⟩) H Hsel
  let I := {i : ℕ × ℕ // valid i.1 i.2}
  have hi (i : I) :
      P[f i.1.1 i.1.2 | run.filtration i.1.1] ≤ᵐ[P] fun ω ↦
      (7600*η*sqrt i.1.2*(sqrt v+((i.1.2:ℝ)/(n-i.1.1:ℕ))^lookBeta *
        scaledResidual o η (n-i.1.1) (W i.1.1 ω)))^v := by
    obtain ⟨hk',ht⟩ := i.2
    have h := run.diss_fixed_window p o hη hv (s := i.1.1) (N := n-i.1.1) (m := i.1.2)
      (by omega) hk' (by omega)
    rwa [show i.1.1+(n-i.1.1-i.1.2) = n-i.1.2 by omega] at h
  have hpos : ∀ᵐ ω ∂P, 0 ≤ P[fun w ↦ f (σ w) (K w) w | hσ.measurableSpace] ω :=
    condExp_nonneg (Filter.Eventually.of_forall fun w ↦ rpow_nonneg (h₀ _ (hk w) _) _)
  filter_upwards [he, ae_all_iff.mpr hi, hpos] with ω heω hiω hposω
  have h := heω.trans_le (hiω ⟨(σ ω,K ω),hk ω,hn ω⟩)
  have ht : 0 < ((n-σ ω:ℕ):ℝ)*η := mul_pos (Nat.cast_pos.mpr (by have := hn ω; have := hk ω; omega)) hη
  have hr : 0 ≤ scaledResidual o η (n-σ ω) (W (σ ω) ω) := by
    dsimp [scaledResidual]
    rw [o.proxDisplacement_eq ht]
    positivity
  apply (rpow_inv_le_iff_of_pos hposω (by positivity) (by linarith : 0 < v)).mpr
  exact h

/-- Manuscript Lemma orbit:diss, for the maximum of all three quantities.
The objective appearing on either side is constructed from the raw loss. -/
theorem FiniteSampleRun.orbit_diss_max
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hconv : Convex ℝ H) (hclosed : IsClosed H) (hη : 0 < η)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ ω, 0 < K ω) (hn : ∀ ω, σ ω+K ω ≤ n) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    ∀ v : ℝ, 2 ≤ v → ∀ᵐ ω ∂P,
      (P[fun w ↦ (dissSize o η W (n-K w) (K w) w)^v | hσ.measurableSpace] ω)^(v⁻¹) ≤
        7600*η*sqrt (K ω)*(sqrt v + ((K ω:ℝ)/(n-σ ω:ℕ))^lookBeta *
          scaledResidual o η (n-σ ω) (W (σ ω) ω)) :=
  fun _ hv ↦ run.diss_stopped_moment p _ hη hv σ K hσ hK hk hn

end LastIterate
