module
public import LastIterate.Spectral.Profile
/-! Effective horizon eta^-2, positive integer clipping and absorption
of a bounded-domain test at a minimizer into the original profile. -/
public section
namespace LastIterate.Spectral
open Real Refinement
@[expose] noncomputable def clipScale (η : ℝ) : ℝ := 1/η^2
@[expose] noncomputable def clipLag (η : ℝ) : ℕ := ⌊clipScale η⌋₊
theorem clip_nonneg (η : ℝ) : 0≤clipScale η := by unfold clipScale;positivity
theorem clip_pos {η : ℝ} (hη : 0<η) : 0<clipScale η := by unfold clipScale;positivity
theorem clip_floor {η : ℝ} (hη : 0<η) (hsmall : η≤1) :
    0<clipLag η ∧ (clipLag η:ℝ)≤clipScale η ∧ 1≤2*η^2*clipLag η := by
  have hp := clip_pos hη
  have hsc : 1≤clipScale η := (one_le_div (sq_pos_of_pos hη)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hsmall hη.le,hsmall])
  have hm : 0<clipLag η := (Nat.one_le_floor_iff _).mpr hsc
  have hf : (clipLag η:ℝ)≤clipScale η := Nat.floor_le hp.le
  have h : clipScale η < (clipLag η:ℝ)+1 := Nat.lt_floor_add_one _
  have h' : 1/η^2≤2*clipLag η := by change clipScale η≤_;linarith only [h,(Nat.one_le_cast.mpr hm : (1:ℝ)≤clipLag η)]
  refine ⟨hm,hf,?_⟩
  linarith only [(div_le_iff₀ (sq_pos_of_pos hη)).mp h']

theorem clip_profile {d x : ℝ} (hd : 1≤d) (hx : 0≤x) :
    min 1 x ≤ 8*profile d (log (1+x)) := by
  let y := min 1 x
  have hy : 0≤y := le_min zero_le_one hx
  have hy₁ : y≤1 := min_le_left .. 
  have h₁ : 0<1+y := by positivity
  let t := log (1+y)
  have ht : 0≤t := log_nonneg (by linarith only [hy])
  have he : 1-(1+y)⁻¹=y/(1+y) := by field_simp;ring
  have hlo := one_sub_inv_le_log_of_pos h₁
  rw [he] at hlo
  have h₂ : y/2≤y/(1+y) := div_le_div_of_nonneg_left hy h₁ (by linarith only [hy₁])
  have ht' : t≤1 := by dsimp [t];linarith only [log_le_sub_one_of_pos h₁,hy₁]
  have hdp := zero_lt_one.trans_le hd
  have ht₁ := small_profile hdp ht ((div_le_self ht hd).trans ht')
  have hh := mul_le_mul_of_nonneg_right (show exp 1+1≤4 by linarith only [exp_one_lt_three.le]) (profile_pos_le hdp ht).1
  have hmon := profile_mono hdp ht (log_le_log h₁ (add_le_add_right (min_le_right 1 x) 1))
  change y≤_
  change y/(1+y)≤t at hlo
  linarith only [hlo,h₂,ht₁,hh,hmon]

theorem test_charge {η l m : ℝ} (hη : 0<η) (hl : 0<l) (hm : 0<m) (hηm : 1≤2*η^2*m) :
    2/(η*(l+m))≤4*η*min 1 (m/l) := by
  have hbase : 2/(η*(l+m))≤4*η*(m/(l+m)) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hηm (by positivity : 0≤l+m)]
  apply hbase.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_min ((div_le_one (by positivity)).mpr (by linarith only [hl.le])) (div_le_div_of_nonneg_left hm.le hl (by linarith only [hm.le]))
end LastIterate.Spectral
