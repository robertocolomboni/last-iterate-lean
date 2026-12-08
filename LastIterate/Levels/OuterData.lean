module

public import LastIterate.Forecast.Cut

/-! Initial prediction and literal rounded cutoff of the outer-level bound. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

@[expose] noncomputable def outerCutoff (n : ℕ) (A : ℝ) : ℕ :=
  max 1 ⌊(n:ℝ)/(1+A)^8⌋₊

theorem outerCutoff_bounds {n : ℕ} (hn : 0<n) {A : ℝ} (hA : 0≤A) :
    0<outerCutoff n A ∧ outerCutoff n A ≤ n ∧
      log ((n:ℝ)/outerCutoff n A) ≤ log 2+8*log (1+A) := by
  let D := (1+A)^8
  let N := outerCutoff n A
  have hD : 1≤D := one_le_pow₀ (by linarith : 1≤1+A)
  have hD' : 0<D := zero_lt_one.trans_le hD
  have hN : 1≤N := le_max_left ..
  have hN' : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hmax : N≤n := max_le hn (by
    apply Nat.floor_le_of_le
    exact div_le_self (Nat.cast_nonneg n) hD)
  have hf := Nat.lt_floor_add_one ((n:ℝ)/D)
  have hc : ((⌊(n:ℝ)/D⌋₊:ℕ):ℝ)≤N := Nat.cast_le.mpr (le_max_right ..)
  have hratio : (n:ℝ)/N ≤ 2*D := by
    apply (div_le_iff₀ hN').mpr
    have h1 : (n:ℝ)/D ≤ 2*N := by linarith only [hf,hc,show (1:ℝ)≤N from Nat.one_le_cast.mpr hN]
    have h2 := (div_le_iff₀ hD').mp h1
    linarith only [h2]
  refine ⟨hN,hmax,(log_le_log (div_pos (Nat.cast_pos.mpr hn) hN') hratio).trans_eq ?_⟩
  rw [log_mul (by norm_num) hD'.ne',show D=(1+A)^8 from rfl,log_pow]
  norm_num

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

/-- The initial forecast is bounded by A²/2 pointwise. The infimum is
handled using ALL feasible comparators, so no risk minimizer is required. -/
theorem forecast_initial_cap (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {n : ℕ} (hn : 0<n) (hdiam : ∀ x∈H,∀ y∈H, ‖x-y‖≤2) (w : Ω) :
    forecastValue o hη W n 0 w ≤ (2/(η*sqrt n))^2/2 := by
  let F := populationRisk μ loss
  let x := W 0 w
  let q := o.orbit η hη x n
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hroot := sqrt_pos.mpr hn'
  have hf (y : E) (hy : y∈H) : F q-F y ≤ 4/(2*n*η) := by
    have h := (o.orbit_run hη x.2 n).last_iterate_le hη hn hy
    have hd := pow_le_pow_left₀ (norm_nonneg _) (hdiam x x.2 y hy) 2
    exact h.trans (div_le_div_of_nonneg_right (by norm_num at hd;exact hd) (by positivity))
  have hmin : F q-4/(2*n*η) ≤ sInf (F '' H) := by
    apply le_csInf (o.nonempty.image F)
    rintro _ ⟨y,hy,rfl⟩
    linarith only [hf y hy]
  change (populationRisk μ loss (o.orbit η hη x (n-0))-optimalRisk H μ loss)/η ≤ _
  rw [Nat.sub_zero]
  change (F q-sInf (F '' H))/η ≤ _
  apply (div_le_iff₀ hη).mpr
  refine (show F q-sInf (F '' H) ≤ 4/(2*n*η) by linarith only [hmin]).trans_eq ?_
  field_simp [hη.ne',hn'.ne',hroot.ne']
  rw [sq_sqrt hn'.le]
  ring

end LastIterate
