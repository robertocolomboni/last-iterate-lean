module

public import LastIterate.Forecast.CutResidual

/-! Eq. (orbit:cut): unconditional terminal forecast positive-part bound.
The diameter condition is pairwise, so an unbounded set cannot satisfy it
through a totalized real-valued diameter. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.orbit_cut
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hconv : Convex ℝ H) (hclosed : IsClosed H) (hη : 0<η)
    (hdiam : ∀ x ∈ H, ∀ y ∈ H, ‖x-y‖ ≤ 2) {k : ℕ} (hk : 0<k) (hkn : k≤n) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let V := forecastValue o hη W n
    let S := fun w ↦ max (V n w-V (n-k) w) 0
    ∀ v : ℝ, 2≤v → (∫ w, (S w)^v ∂P)^(v⁻¹) ≤ 200000000000000*cutoffCost η v k n := by
  intro o V S v hv
  let u := n-k
  let M := forecastVariation o hη W n u (k-1)
  let c : ℝ := 5000000000
  let T := fun w ↦ 1+log k+v+sqrt v*scaledResidual o η k (W u w)
  let C := cutoffCost η v k n
  have hnu : u+k=n := Nat.sub_add_cancel hkn
  have hv' : 0<v := by linarith
  have hlog : 0≤log k := log_nonneg (Nat.one_le_cast.mpr hk)
  have hC : 1≤C := by
    have hrem : 0≤sqrt v*((k:ℝ)/n)^lookBeta*(2/(η*sqrt n)) := by positivity
    dsimp [C,cutoffCost];linarith only [hlog,hv'.le,hrem]
  have hB : 0≤15200*C := mul_nonneg (by norm_num) (by linarith)
  obtain ⟨hT₀,hTi,hT⟩ := run.cut_residual_moment p o hη hk hkn hdiam hv
  have hvar := run.variation_residual_window p o hη (by decide : 0<1) (show 1≤k by omega) hnu.le hv
  rw [hnu] at hvar
  simp only [Nat.cast_one,div_one] at hvar
  have hR := condExp_restart_power (X := M) (T := T) (B := fun _ ↦ 15200*C)
    (by norm_num : (0:ℝ)≤5000000000) (run.filtration.mono (Nat.zero_le u)) (run.filtration.le u)
    hT₀ (fun _ ↦ hB) hTi hvar hT
  have hS₀ w : 0≤S w := le_max_right ..
  have hV (i) (hi : i≤n) : Measurable (V i) := (run.forecastValue_adapted p o hη hi n).mono (run.filtration.le _) le_rfl
  have hSm : Measurable S := ((hV n le_rfl).sub (hV u (Nat.sub_le ..))).max measurable_const
  have hdom : ∀ᵐ w ∂P, S w≤M w+2 := by
    filter_upwards [run.forecast_jump p o hη] with w hw
    have h₁ := hw (n-1) (by omega)
    rw [Nat.sub_add_cancel (show 1≤n by omega)] at h₁
    have h₂ : |V (u+(k-1)) w-V u w| ≤ M w :=
      Finset.le_sup' (fun i ↦ |V (u+i) w - V u w|) (s := Finset.range (k-1+1))
        (b := k-1) (by simp)
    rw [show u+(k-1)=n-1 by omega] at h₂
    change |V n w-V (n-1) w| ≤ 2 at h₁
    have h₃ : 0≤M w := forecastVariation_nonneg o hη W n u (k-1) w
    apply max_le
    · linarith only [h₁,h₂,le_abs_self (V n w-V (n-1) w),le_abs_self (V (n-1) w-V u w)]
    · linarith
  have hMi := integrable_bounded_rpow (run.forecastVariation_measurable p o hη n (s := u) (h := k-1) (by omega))
    (forecastVariation_nonneg o hη W n u (k-1)) ((run.forecastVariation_cap p o hη).mono
      fun _ hw ↦ hw u (k-1) (by omega)) hv'.le
  have hb (_w : Ω) : 0≤(100000000000000:ℝ)*C := by positivity [show 0≤C by linarith]
  let D := fun _ : Ω ↦ (100000000000000:ℝ)*C
  have hMR : P[fun w ↦ (M w)^v | run.filtration 0] ≤ᵐ[P] fun w ↦ (D w)^v :=
    hR.trans (Filter.Eventually.of_forall fun w ↦ rpow_le_rpow (mul_nonneg (by norm_num) hB)
      (show 5000000000*(15200*C)≤D w by dsimp [D];linarith only [hC]) hv'.le)
  have h2R : P[(fun _ : Ω ↦ (2:ℝ)^v) | run.filtration 0] ≤ᵐ[P] fun w ↦ (D w)^v := by
    rw [condExp_const (run.filtration.le 0)]
    exact Filter.Eventually.of_forall fun w ↦ rpow_le_rpow (by norm_num) (by dsimp [D];linarith only [hC]) hv'.le
  let U := fun w ↦ M w+2
  have hUm : Measurable U := (run.forecastVariation_measurable p o hη n (s := u) (h := k-1) (by omega)).add_const _
  have hU₀ w : 0≤U w := add_nonneg (forecastVariation_nonneg o hη W n u (k-1) w) (by norm_num)
  have hUcap : ∀ᵐ w ∂P, U w≤2*n+2 := (run.forecastVariation_cap p o hη).mono (fun w hw ↦
    add_le_add_left (hw u (k-1) (by omega)) 2)
  have hUi := integrable_bounded_rpow hUm hU₀ hUcap hv'.le
  have hScap : ∀ᵐ w ∂P, S w≤2*n+2 := by
    filter_upwards [hdom,hUcap] with w h₁ h₂
    exact h₁.trans h₂
  have hSi := integrable_bounded_rpow hSm hS₀ hScap hv'.le
  have hp := condExp_two_majorants (by linarith : 1≤v) (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1)
    (by norm_num) U M (fun _ ↦ 2) D hUm hU₀ (forecastVariation_nonneg o hη W n u (k-1)) (fun _ ↦ by norm_num)
    hb (fun w ↦ by simp [U]) hMi (integrable_const _) hMR h2R
  have hcomp := condExp_mono (m := run.filtration 0) hSi hUi (hdom.mono fun w hw ↦ rpow_le_rpow (hS₀ w) hw hv'.le)
  have hfinal : P[fun w ↦ (S w)^v | run.filtration 0] ≤ᵐ[P] fun _ ↦ (200000000000000*C)^v := by
    convert hcomp.trans hp using 1
    ext w
    dsimp [D];ring_nf
  have hInt := integral_mono_ae integrable_condExp (integrable_const _) hfinal
  rw [integral_condExp (run.filtration.le 0),integral_const,probReal_univ,one_smul] at hInt
  exact (rpow_inv_le_iff_of_pos (integral_nonneg fun w ↦ rpow_nonneg (hS₀ w) _) (by
    change 0≤200000000000000*C;positivity [show 0≤C by linarith]) hv').mpr hInt

end LastIterate
