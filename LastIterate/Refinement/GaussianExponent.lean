module
public import LastIterate.Refinement.LevelScale

/-! Keep the sharper explicit intermediate exponent quoted in the text
even though its weaker consequence already suffices to absorb d events. -/
@[expose] public section
namespace LastIterate.Refinement
open Real LastIterate.Localization
theorem gaussian_exponent {d : ℕ} (hd : 0<d) {T U L : ℝ} (hT : 0≤T) (hU : 0<U)
    (hL : T*dimPenalty d≤L) :
    T^2*(d:ℝ)^2/(441*U*refineLog d^3) ≤ L^2/((20*(d:ℝ)+1)^2*(U*refineLog d)) := by
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hℓ := zero_lt_one.trans_le (refine_log hd).1
  have h₀ : 0≤L := (mul_nonneg hT (div_nonneg (sq_nonneg _) hℓ.le)).trans hL
  change T*((d:ℝ)^2/refineLog d) ≤ L at hL
  rw [←mul_div_assoc,div_le_iff₀ hℓ] at hL
  have h₁ := pow_le_pow_left₀ (mul_nonneg hT (sq_nonneg (d:ℝ))) hL 2
  have h₂ := pow_le_pow_left₀ (show 0≤20*(d:ℝ)+1 by positivity) (by linarith : 20*(d:ℝ)+1≤21*d) 2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0≤T^2*(d:ℝ)^2*U*refineLog d by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0≤441*U*refineLog d by positivity)
  nlinarith only [h₃,h₄]
end LastIterate.Refinement
