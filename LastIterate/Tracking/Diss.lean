module

public import LastIterate.Tracking.DissStopped

/-! All three clauses of the manuscript's stopped dissipation lemma. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem condLp_mono_of_bounded {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h₀ : ∀ ω, 0 ≤ X ω) (hXY : ∀ ω, X ω ≤ Y ω) {M v : ℝ} (hM : ∀ᵐ ω ∂P, Y ω ≤ M)
    (hv : 0 < v) (m : MeasurableSpace Ω) :
    (fun ω ↦ (P[fun w ↦ (X w)^v | m] ω)^(v⁻¹)) ≤ᵐ[P]
      fun ω ↦ (P[fun w ↦ (Y w)^v | m] ω)^(v⁻¹) := by
  let := mΩ
  have h₁ : ∀ᵐ w ∂P, X w ≤ M := hM.mono (fun w hw ↦ (hXY w).trans hw)
  have hxi := integrable_bounded_rpow hX h₀ h₁ hv.le
  have hyi := integrable_bounded_rpow hY (fun ω ↦ (h₀ ω).trans (hXY ω)) hM hv.le
  have hpow := condExp_mono (m := m) hxi hyi (Filter.Eventually.of_forall fun w ↦
    rpow_le_rpow (h₀ w) (hXY w) hv.le)
  have hce : ∀ᵐ ω ∂P, 0 ≤ P[fun w ↦ (X w)^v | m] ω :=
    condExp_nonneg (Filter.Eventually.of_forall fun w ↦ rpow_nonneg (h₀ w) _)
  filter_upwards [hce,hpow] with w h₁ h₂
  exact rpow_le_rpow h₁ h₂ (inv_nonneg.mpr hv.le)

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- Lemma orbit:diss, including the terminal displacement at W_n, with the
lag measurable at the stopping time σ. All three simultaneous inequalities
use the same universal numerical constant and the objective of the raw risk. -/
theorem FiniteSampleRun.orbit_diss
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hconv : Convex ℝ H) (hclosed : IsClosed H) (hη : 0 < η)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ ω, 0 < K ω) (hn : ∀ ω, σ ω+K ω ≤ n) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let start := fun w ↦ o.proxDisplacement (K w*η) (W (n-K w) w)
    let finish := fun w ↦ o.proxDisplacement (K w*η) (W n w)
    let motion := fun w ↦ windowMotion W (n-K w) (K w) w
    ∀ v : ℝ, 2 ≤ v → ∀ᵐ ω ∂P,
      let b := 7600*η*sqrt (K ω)*(sqrt v + ((K ω:ℝ)/(n-σ ω:ℕ))^lookBeta *
          scaledResidual o η (n-σ ω) (W (σ ω) ω))
      (P[fun w ↦ (start w)^v | hσ.measurableSpace] ω)^(v⁻¹) ≤ b ∧
      (P[fun w ↦ (finish w)^v | hσ.measurableSpace] ω)^(v⁻¹) ≤ b ∧
      (P[fun w ↦ (motion w)^v | hσ.measurableSpace] ω)^(v⁻¹) ≤ b := by
  intro o start finish motion v hv
  let A := fun w ↦ dissSize o η W (n-K w) (K w) w
  let good := fun k ↦ 0 < k ∧ k ≤ n
  have hg (ω) : good (K ω) := ⟨hk ω,by have := hn ω; omega⟩
  have hKm := hK.mono hσ.measurableSpace_le le_rfl
  have hW (i) (hi : i ≤ n) : Measurable (fun ω ↦ (W i ω:E)) :=
    measurable_subtype_coe.comp ((run.adapted i hi).mono (run.filtration.le i) le_rfl)
  have hr (k : ℕ) (hk' : 0 < k) : Measurable (o.proxDisplacement (k*η)) :=
    (o.proxDisplacement_lipschitz (mul_pos (Nat.cast_pos.mpr hk') hη)).continuous.measurable
  have hA : Measurable A := measurable_selected_lag hKm _ good hg fun _ ⟨hk',hkn⟩ ↦
    run.dissSize_measurable o hη hk' (by omega)
  have hstart : Measurable start := measurable_selected_lag hKm
    (fun k w ↦ o.proxDisplacement (k*η) (W (n-k) w)) good hg fun k hh ↦
      (hr k hh.1).comp (hW _ (Nat.sub_le ..))
  have hfinish : Measurable finish := measurable_selected_lag hKm
    (fun k w ↦ o.proxDisplacement (k*η) (W n w)) good hg fun k hh ↦
      (hr k hh.1).comp (hW _ le_rfl)
  have hmotion : Measurable motion := measurable_selected_lag hKm
    (fun k ↦ windowMotion W (n-k) k) good hg fun k ⟨_,hkn⟩ ↦
      Finset.measurable_range_sup'' (fun j (hj : j ≤ k) ↦
        ((hW (n-k+j) (by omega)).sub (hW _ (Nat.sub_le ..))).norm)
  have hR₀ (w) (x : H) : 0 ≤ o.proxDisplacement (K w*η) x := by
    rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr (hk w)) hη)]
    positivity
  have hM₀ (w) : 0 ≤ motion w := by
    have hh : 0 ∈ Finset.range (K w+1) := by simp
    exact (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖(W (n-K w+j) w:E)-W (n-K w) w‖) hh)
  have hcap : ∀ᵐ w ∂P, A w ≤ 6*n*η := by
    filter_upwards [run.dissSize_cap p o hη] with w hw
    exact hw _ _ (hk w) (by have := hn w; omega)
  have hc {X : Ω → ℝ} (hX : Measurable X) (h₀ : ∀ w, 0 ≤ X w) (hdom : ∀ w, X w ≤ A w) :=
    (condLp_mono_of_bounded hX hA h₀ hdom hcap (by linarith : 0 < v) hσ.measurableSpace).trans
      (run.diss_stopped_moment p o hη hv σ K hσ hK hk hn)
  have h₁ := hc hstart (fun w ↦ hR₀ w _) fun _ ↦ (le_max_left ..).trans (le_max_left ..)
  have h₂ := hc hfinish (fun w ↦ hR₀ w _) fun w ↦ by
    change o.proxDisplacement _ (W n w) ≤ max (max _ (o.proxDisplacement _ (W (n-K w+K w) w))) _
    rw [Nat.sub_add_cancel (hg w).2]
    exact (le_max_right ..).trans (le_max_left ..)
  have h₃ := hc hmotion hM₀ fun _ ↦ le_max_right ..
  filter_upwards [h₁,h₂,h₃] with ω h₁ω h₂ω h₃ω
  exact ⟨h₁ω,h₂ω,h₃ω⟩

end LastIterate
