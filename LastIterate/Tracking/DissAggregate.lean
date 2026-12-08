module

public import LastIterate.Tracking.CondBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A finite weighted conditional-moment estimate with a *random* common
upper bound. This retains the residual that is known at the starting time. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem condExp_weighted_random_majorant {ι : Type*} {p T : ℝ} (hp : 1 ≤ p) (hT : 0 < T)
    (t : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (hwT : ∑ i ∈ t, w i ≤ T)
    (Y : ι → Ω → ℝ) (hpos : ∀ i ∈ t, ∀ ω, 0 ≤ Y i ω)
    (hint : ∀ i ∈ t, Integrable (fun ω ↦ (Y i ω)^p) P)
    (B : Ω → ℝ) (hB : ∀ ω, 0 ≤ B ω)
    (hc : ∀ i ∈ t, P[fun ω ↦ (Y i ω)^p | m] ≤ᵐ[P] fun ω ↦ (B ω)^p)
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    (hle : ∀ᵐ ω ∂P, X ω ≤ ∑ i ∈ t, w i * Y i ω) :
    P[fun ω ↦ (X ω)^p | m] ≤ᵐ[P] fun ω ↦ (T*B ω)^p := by
  let v (i) := w i/T
  have hv (i) (hi : i ∈ t) : 0 ≤ v i := div_nonneg (hw i hi) hT.le
  have hv1 : ∑ i ∈ t, v i ≤ 1 := by
    simpa only [v,← Finset.sum_div,div_le_one hT] using hwT
  let Z (i : ι) := v i • fun ω ↦ (Y i ω)^p
  have hZi (i) (hi : i ∈ t) : Integrable (Z i) P := (hint i hi).smul _
  have hsumI := integrable_finsetSum' t hZi
  have hp' : 0 < p := by linarith
  let U := fun ω ↦ X ω/T
  have hpow : (fun ω ↦ (U ω)^p) ≤ᵐ[P] ∑ i ∈ t, Z i := by
    filter_upwards [hle] with ω hω
    have hu : U ω ≤ ∑ i ∈ t, v i * Y i ω := by
      have he : ∀ i, v i*Y i ω = (w i*Y i ω)/T := fun i ↦ by dsimp [v]; ring
      simp only [he,← Finset.sum_div]
      exact div_le_div_of_nonneg_right hω hT.le
    have hj := (convexOn_rpow hp).map_add_sum_le (t := t) (p := fun i ↦ Y i ω)
      (q := (0:ℝ)) hv (v := 1-∑ i ∈ t, v i) (by ring) (fun i hi ↦ hpos i hi ω)
      (sub_nonneg.mpr hv1) (by simp)
    exact (rpow_le_rpow (div_nonneg (hX₀ ω) hT.le) hu hp'.le).trans (by
      simpa only [smul_eq_mul, mul_zero, zero_add, zero_rpow hp'.ne', Z, Pi.smul_apply,
        Finset.sum_apply] using hj)
  have hUi : Integrable (fun ω ↦ (U ω)^p) P := hsumI.mono' ((hX.div_const T).pow_const p).aestronglyMeasurable
    (hpow.mono fun ω hh ↦ by
      rw [Real.norm_of_nonneg (rpow_nonneg (show 0 ≤ U ω from div_nonneg (hX₀ ω) hT.le) p)]
      exact hh)
  have hZ (i) (hi : i ∈ t) : P[Z i | m] ≤ᵐ[P] fun ω ↦ v i*(B ω)^p := by
    filter_upwards [condExp_smul (μ := P) (v i) (fun ω ↦ (Y i ω)^p) m,
      hc i hi] with ω h₁ h₂
    exact h₁.trans_le (mul_le_mul_of_nonneg_left h₂ (hv i hi))
  have hall := (Finset.eventually_all _).mpr hZ
  have he : (fun ω ↦ (X ω)^p) = T^p • (fun ω ↦ (U ω)^p) := by
    funext ω
    rw [Pi.smul_apply, smul_eq_mul, ← mul_rpow hT.le (div_nonneg (hX₀ _) hT.le)]
    rw [show T*U ω = X ω from mul_div_cancel₀ _ hT.ne']
  rw [he]
  filter_upwards [condExp_mono (m := m) hUi hsumI hpow, condExp_finsetSum hZi m, hall,
    condExp_smul (μ := P) (T^p) (fun ω ↦ (U ω)^p) m] with ω h₁ h₂ h₃ h₄
  rw [h₂, Finset.sum_apply] at h₁
  rw [h₄, Pi.smul_apply, smul_eq_mul, mul_rpow hT.le (hB ω)]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hT.le _)
  refine h₁.trans ((Finset.sum_le_sum h₃).trans ?_)
  rw [← Finset.sum_mul]
  simpa using mul_le_mul_of_nonneg_right hv1 (rpow_nonneg (hB ω) p)

/-- Append three distinguished terms after a finite regular prefix. -/
@[expose] def appendThree {α : Type*} (l : ℕ) (f : ℕ → α) (a b c : α) (j : ℕ) : α :=
  if j < l then f j else if j = l then a else if j = l+1 then b else c

theorem sum_appendThree {α : Type*} [AddCommMonoid α] (l : ℕ) (f : ℕ → α) (a b c : α) :
    ∑ j ∈ Finset.range (l+3), appendThree l f a b c j = ∑ j ∈ Finset.range l, f j + a + b + c := by
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range l, appendThree l f a b c j = ∑ j ∈ Finset.range l, f j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [appendThree,Finset.mem_range.mp hj]
  rw [hsum]
  simp [appendThree]

end LastIterate
