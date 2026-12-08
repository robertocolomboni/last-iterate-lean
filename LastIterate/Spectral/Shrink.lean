module
public import LastIterate.Tracking.Lookback
public import LastIterate.Spectral.Elementary
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Spectral
open Real MeasureTheory
@[expose] noncomputable def shrinkDen (A : ℝ) : ℝ := (1+A)^(1/(2*lookBeta))
@[expose] noncomputable def shrink (h : ℕ) (A : ℝ) : ℕ := max 1 ⌊(h:ℝ)/shrinkDen A⌋₊
theorem shrink_geom {A : ℝ} (hA : 0≤A) {h : ℕ} (hh : 0<h) :
    let m := shrink h A
    1≤m ∧ m≤h ∧ (h:ℝ)/m≤2*shrinkDen A ∧
      (m≠1 → ∀ j≤m,((j:ℝ)/h)^lookBeta*sqrt A≤1) := by
  intro m
  let D := shrinkDen A
  have hu : 1≤1+A := by linarith
  have hd : 1≤D := Real.one_le_rpow hu (by positivity [lookBeta_pos])
  have hD := zero_lt_one.trans_le hd
  have hm : 1≤m := le_max_left ..
  have h₀ : (1:ℝ)≤m := by exact_mod_cast hm
  have h₁ : m≤h := max_le hh (Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) hd))
  have hF := Nat.lt_floor_add_one ((h:ℝ)/D)
  have h₂ : (h:ℝ)/D≤2*m := by
    have hem : (⌊(h:ℝ)/D⌋₊:ℝ)≤m := Nat.cast_le.mpr (le_max_right ..)
    linarith only [hF,hem,h₀]
  have hratio : (h:ℝ)/m≤2*D := by
    apply (div_le_iff₀ (zero_lt_one.trans_le h₀)).mpr
    have h' := (div_le_iff₀ hD).mp h₂; linarith only [h']
  refine ⟨hm,h₁,hratio,?_⟩
  intro hne j hj
  have hm' : m=⌊(h:ℝ)/D⌋₊ := max_eq_right (by
    by_contra! hz
    have he : m=1 := max_eq_left hz.le
    exact hne he)
  have hq : (m:ℝ)≤(h:ℝ)/D := hm' ▸ Nat.floor_le (by positivity)
  have hj' : (j:ℝ)/h≤D⁻¹ := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hh : 0<(h:ℝ))).mpr
    exact ((Nat.cast_le.mpr hj).trans hq).trans_eq (by rw [div_eq_mul_inv,mul_comm])
  have he : D^lookBeta=sqrt (1+A) := by
    dsimp [D,shrinkDen];rw [←Real.rpow_mul (by positivity),(by field_simp [lookBeta_pos.ne'] : 1/(2*lookBeta)*lookBeta=(1:ℝ)/2),sqrt_eq_rpow]
  have hpow := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg j (α:=ℝ)) (Nat.cast_nonneg h)) hj' lookBeta_pos.le
  rw [Real.inv_rpow hD.le,he] at hpow
  have hs : sqrt A≤sqrt (1+A) := sqrt_le_sqrt (by linarith)
  exact (mul_le_mul hpow hs (sqrt_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (sqrt_pos.mpr (by positivity)).ne')

theorem shrink_log {A : ℝ} (hA : 0≤A) {h : ℕ} (hh : 0<h) :
    log ((h:ℝ)/(shrink h A:ℕ)) ≤ log 2+(1/(2*lookBeta))*log (1+A) := by
  have hgeom := shrink_geom hA hh
  have hm : 0<(shrink h A:ℝ) := Nat.cast_pos.mpr hgeom.1
  refine (log_le_log (div_pos (Nat.cast_pos.mpr hh) hm) hgeom.2.2.1).trans_eq ?_
  rw [log_mul (by norm_num) (by dsimp [shrinkDen];positivity),shrinkDen,log_rpow (by positivity)]
end LastIterate.Spectral
