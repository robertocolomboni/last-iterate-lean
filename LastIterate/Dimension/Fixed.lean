module
public import LastIterate.Dimension.Calibration
public import LastIterate.Dimension.Slow

/-! The fixed-stepsize lower bound on the centered unit ball. -/
public section
namespace LastIterate.Dimension
open Real
noncomputable section

theorem dim_fixed {n d : ℕ} (hn : 0<n) (hd : 0<d) {η : ℝ} (hη : 0<η) :
    (1/30000:ℝ)*min 1 (((n:ℝ)*η)⁻¹+η*height d (cutoff n η))≤unitWorst d n η := by
  let M := cutoff n η
  let h := height d M
  let R := unitWorst d n η
  have hosc := absolute_ball hd hn hη
  have hR : 0≤R := (le_min zero_le_one (by linarith)).trans hosc
  have hslow := (slow_floor hn hη).trans (slow_affine_ball hd hn hη)
  change 1/30000*min 1 (((n:ℝ)*η)⁻¹+η*h)≤R
  by_cases he : 1<η
  · have hp : 1/2≤min 1 (η/2) := le_min (by norm_num) (by linarith)
    linarith only [hp.trans hosc,min_le_left 1 (((n:ℝ)*η)⁻¹+η*h)]
  have he' := le_of_not_gt he
  have hh : 1≤h := height_one hd (cutoff_one ..)
  have hhR : η*h≤12800*R := by
    by_cases hs : d≤2 ∨ M<10000
    · have h200 := height_small (cutoff_one ..) hs
      have h2 : η/2≤R := (min_eq_right (show η/2≤1 by linarith)).ge.trans hosc
      linarith only [h2,hR,mul_le_mul_of_nonneg_left h200 hη.le]
    · push Not at hs
      let k := phasesFor d M
      obtain ⟨_,hk,hsteps,hkh⟩ := calibration (by omega : 3≤d) (show 100≤M by linarith [hs.2])
      have hnM := cutoff_le_n hn η
      have hm : steps k≤n := by exact_mod_cast hsteps.trans hnM
      have hsqrt : sqrt (steps k)≤η⁻¹ := by
        apply (sqrt_le_iff).mpr
        exact ⟨(inv_pos.mpr hη).le,hsteps.trans (cutoff_le_inv hη he')⟩
      have hfit : η*(1/4)*sqrt (steps k)≤1/2 := by
        have hp := mul_le_mul_of_nonneg_left hsqrt hη.le
        rw [mul_inv_cancel₀ hη.ne'] at hp
        linarith
      have hdly := dim_delay hk hm hη (by norm_num : (0:ℝ)<1/4) (by norm_num) hfit
      change η*(1/4)^2*k/4≤R at hdly
      change h≤200*k at hkh
      linarith only [mul_le_mul_of_nonneg_left hkh hη.le,hdly]
  have hηh := mul_nonneg hη.le (zero_le_one.trans hh)
  have htr : min 1 (((n:ℝ)*η)⁻¹+η*h)≤min 1 (((n:ℝ)*η)⁻¹)+η*h := by
    rcases le_total 1 (((n:ℝ)*η)⁻¹) with h1|h1
    · rw [min_eq_left h1]; exact (min_le_left ..).trans (by linarith)
    · rw [min_eq_right h1]; exact min_le_right ..
  linarith only [htr,hslow,hhR,hR]

end
end LastIterate.Dimension
