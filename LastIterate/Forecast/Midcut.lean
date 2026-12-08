module

public import LastIterate.Forecast.MidcutWindow

/-! Stopped, normalized final-window cutoff, including each of the three
variables named in the manuscript. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.midcut_stopped_max
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {v : ℝ} (hv : 2≤v)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ w,0<K w)
    (hhalf : ∀ w, K w≤(n-σ w)/2) :
    ∀ᵐ w ∂P, (P[fun a ↦ (scaledDiss o η W (n-K a) (K a) a)^v | hσ.measurableSpace] w)^(v⁻¹) ≤
      730000*(sqrt v+(2*(K w:ℝ)/(n-σ w:ℕ))^lookBeta*midpointSlope o hη (n-σ w) (W (σ w) w)) := by
  let valid := fun s k ↦ 0<k ∧ k≤(n-s)/2
  let I := {i : ℕ × ℕ // valid i.1 i.2}
  let A := fun k ↦ scaledDiss o η W (n-k) k
  let f := fun (_ : ℕ) k w ↦ (A k w)^v
  let good := fun k ↦ 0<k ∧ k≤n
  have hg w : good (K w) := ⟨hk w,by have := hhalf w;omega⟩
  have hdata k (hh : good k) := run.scaled_diss_data p o hη hh.1
    (show n-k+k≤n by have := hh.2;omega)
  have hsel := measurable_selected_lag (hK.mono hσ.measurableSpace_le le_rfl) A good hg
    (fun k hh ↦ (hdata k hh).2.1)
  have hI s k (hh : valid s k) : Integrable (f s k) P := by
    have gg : good k := ⟨hh.1,by have := hh.2;omega⟩
    exact integrable_bounded_rpow (hdata k gg).2.1 (hdata k gg).1 (hdata k gg).2.2 (by linarith)
  have h₀ w : 0≤A (K w) w := (hdata (K w) (hg w)).1 w
  have hcap : ∀ᵐ w ∂P, A (K w) w ≤ 6*n := by
    have hi (k : {k : ℕ // good k}) := (hdata k k.2).2.2
    filter_upwards [ae_all_iff.mpr hi] with w hw
    exact hw ⟨K w,hg w⟩
  have hi := integrable_bounded_rpow hsel h₀ hcap (show 0≤v by linarith)
  have he := condExp_selected_window run.filtration hσ hK f valid (fun w ↦ ⟨hk w,hhalf w⟩) hI hi
  have hall (i : I) := run.midcut_window p o hη (s := i.1.1) (N := n-i.1.1) i.2.1 i.2.2
    (Nat.add_sub_of_le (by have := i.2.1;have := i.2.2;omega)) hv
  have hpos : ∀ᵐ w ∂P, 0≤ P[fun a ↦ f (σ a) (K a) a | hσ.measurableSpace] w :=
    condExp_nonneg (Filter.Eventually.of_forall fun w ↦ rpow_nonneg (h₀ w) v)
  filter_upwards [he,ae_all_iff.mpr hall,hpos] with w h₁ h₂ h₃
  have hθ : 0≤midpointSlope o hη (n-σ w) (W (σ w) w) := mul_nonneg (sqrt_nonneg _) Metric.infDist_nonneg
  exact (rpow_inv_le_iff_of_pos h₃ (by positivity) (by linarith : 0<v)).mpr
    (h₁.trans_le (h₂ ⟨(σ w,K w),hk w,hhalf w⟩))

/-- Paragraph orbit:cutoff, first assertion, also called midcut. The last
iterate is literally W_n, and the third quantity is the inclusive maximum
of actual motions. Normalization occurs INSIDE the stopped moment. -/
theorem FiniteSampleRun.orbit_midcut
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hconv : Convex ℝ H) (hclosed : IsClosed H) (hη : 0<η)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ w,0<K w)
    (hhalf : ∀ w, K w≤(n-σ w)/2) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let d := fun w ↦ η*sqrt (K w)
    let X := fun w ↦ o.proxDisplacement (K w*η) (W (n-K w) w)/d w
    let Y := fun w ↦ o.proxDisplacement (K w*η) (W n w)/d w
    let Z := fun w ↦ windowMotion W (n-K w) (K w) w/d w
    ∀ v : ℝ, 2≤v → ∀ᵐ w ∂P, let N := n-σ w
      let B := 730000*(sqrt v+(2*(K w:ℝ)/N)^lookBeta*midpointSlope o hη N (W (σ w) w))
      (P[fun a ↦ (X a)^v | hσ.measurableSpace] w)^(v⁻¹)≤B ∧
      (P[fun a ↦ (Y a)^v | hσ.measurableSpace] w)^(v⁻¹)≤B ∧
      (P[fun a ↦ (Z a)^v | hσ.measurableSpace] w)^(v⁻¹)≤B := by
  intro o d X Y Z v hv
  let M := fun w ↦ scaledDiss o η W (n-K w) (K w) w
  let good := fun k ↦ 0<k ∧ k≤n
  have hg w : good (K w) := ⟨hk w,by have := hhalf w;omega⟩
  have hKm := hK.mono hσ.measurableSpace_le le_rfl
  have hW i (hi : i≤n) : Measurable (fun w ↦ (W i w:E)) :=
    measurable_subtype_coe.comp ((run.adapted i hi).mono (run.filtration.le i) le_rfl)
  have hd : Measurable d := measurable_const.mul (((measurable_of_countable (fun i : ℕ ↦ (i:ℝ))).comp hKm).sqrt)
  have hdp w : 0≤d w := mul_nonneg hη.le (sqrt_nonneg _)
  have hr (k : ℕ) (h₁ : 0<k) : Measurable (o.proxDisplacement (k*η)) :=
    (o.proxDisplacement_lipschitz (mul_pos (Nat.cast_pos.mpr h₁) hη)).continuous.measurable
  have hX : Measurable X := (measurable_selected_lag hKm
    (fun k w ↦ o.proxDisplacement (k*η) (W (n-k) w)) good hg
    (fun k hh ↦ (hr k hh.1).comp (hW _ (Nat.sub_le ..)))).div hd
  have hY : Measurable Y := (measurable_selected_lag hKm
    (fun k w ↦ o.proxDisplacement (k*η) (W n w)) good hg
    (fun k hh ↦ (hr k hh.1).comp (hW _ le_rfl))).div hd
  have hZ : Measurable Z := (measurable_selected_lag hKm (fun k ↦ windowMotion W (n-k) k) good hg
    (fun k ⟨_,hkn⟩ ↦ Finset.measurable_range_sup'' (fun i (hi : i≤k) ↦
      ((hW (n-k+i) (by omega)).sub (hW _ (Nat.sub_le ..))).norm))).div hd
  have hdata k (hh : good k) := run.scaled_diss_data p o hη hh.1
    (show n-k+k≤n by have := hh.2;omega)
  have hM : Measurable M := measurable_selected_lag hKm _ good hg (fun k hh ↦ (hdata k hh).2.1)
  have hcap : ∀ᵐ w ∂P, M w≤6*n := by
    have hi (k : {k : ℕ // good k}) := (hdata k k.2).2.2
    filter_upwards [ae_all_iff.mpr hi] with w hw
    exact hw ⟨K w,hg w⟩
  have hh {F : Ω → ℝ} (hm : Measurable F) (h₀ : ∀ w,0≤F w) (hf : ∀ w,F w≤M w) :=
    (condLp_mono_of_bounded hm hM h₀ hf hcap (by linarith : 0<v) hσ.measurableSpace).trans
      (run.midcut_stopped_max p o hη hv σ K hσ hK hk hhalf)
  have hR w (x : H) : 0≤o.proxDisplacement (K w*η) x := by
    rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr (hk w)) hη)];positivity
  have h₁ := hh hX (fun w ↦ div_nonneg (hR w _) (hdp w)) (fun w ↦
    div_le_div_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) (hdp w))
  have h₂ := hh hY (fun w ↦ div_nonneg (hR w _) (hdp w)) (fun w ↦ by
    apply div_le_div_of_nonneg_right _ (hdp w)
    change _ ≤ max (max _ (o.proxDisplacement _ (W (n-K w+K w) w))) _
    rw [Nat.sub_add_cancel (hg w).2]
    exact (le_max_right ..).trans (le_max_left ..))
  have h₃ := hh hZ (fun w ↦ div_nonneg ((norm_nonneg _).trans (Finset.le_sup'
    (fun j ↦ ‖(W (n-K w+j) w:E)-W (n-K w) w‖) (s := Finset.range (K w+1)) (b := 0) (by simp))) (hdp w))
    (fun w ↦ div_le_div_of_nonneg_right (le_max_right ..) (hdp w))
  filter_upwards [h₁,h₂,h₃] with w h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end LastIterate
