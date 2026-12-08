module
public import LastIterate.Cross.NumericalConfig
import Mathlib.Tactic.Linarith

/-! The rounded date with a potentially enormous number of future lags
only costs the logarithm of its span. Retain the finite min with n. -/
@[expose] public section
namespace LastIterate.Cross
open Real

noncomputable def travelBase (T : ℝ) (Q : ℕ) : ℝ := 8+(T+2)*log Q
noncomputable def travelScale (J : ℝ) : ℝ := exp 1*10^12*(10+J)
noncomputable def roomSum (d s L u z : ℝ) := 1+d+s+log (1+L)+u+sqrt u*z

theorem travel_base_bound {Q R : ℕ} {T d s : ℝ} (hQ : 0<Q) (hT : 1≤T) (hd : 1≤d) (hs : 1≤s)
    (hR : (R:ℝ)≤T*(d+s)+1) :
    0≤travelBase T Q ∧ log (span Q R) ≤ travelBase T Q*(1+d+s) := by
  have hq : 0≤log (Q:ℝ) := log_nonneg (Nat.one_le_cast.mpr hQ)
  have ht : 0≤T+2 := by linarith
  refine ⟨by dsimp [travelBase]; positivity,?_⟩
  have hR' : (R:ℝ)+1 ≤ (T+2)*(1+d+s) := by nlinarith only [hR,hd,hs,hT]
  simp only [span,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num : (8:ℝ)≠0)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hQ.ne')),log_pow,Nat.cast_add,Nat.cast_one]
  dsimp [travelBase]
  nlinarith only [mul_le_mul_of_nonneg_right hR' hq,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),hd,hs]

theorem travel_bounds {Q R d n : ℕ} {T s L u z : ℝ} (hn : 0<n) (hQ : 0<Q) (hT : 1≤T)
    (hd : 0<d) (hs : 1≤s) (hR : (R:ℝ)≤T*(d+s)+1) (hL : 1≤L) (hu : 0≤u) (hz : 0≤z) :
    let J := travelBase T Q
    let W := roomSum d s L u z
    1+log (cutoff n Q R L)+2*u ≤ (212+2*J)*W ∧
    ∀ i≤n-cutoff n Q R L, cutoff n Q R L<n →
      exp 1*(1000000000000*forecastCost (n-i) (stageT n Q R L i) u z) ≤ travelScale J*W := by
  intro J W
  have hd' : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  obtain ⟨hJ,hspan⟩ := travel_base_bound hQ hT hd' hs hR
  change 0≤J at hJ
  have hl : 0≤log (1+L) := log_nonneg (by linarith)
  have hsz := mul_nonneg (sqrt_nonneg u) hz
  have hwbase : 1+(d:ℝ)+s≤W := by dsimp [W,roomSum]; linarith
  have hw1 : 1≤W := by linarith
  have hwu : u≤W := by dsimp [W,roomSum]; linarith
  have hwl : log (1+L)≤W := by dsimp [W,roomSum]; linarith
  have hwc : 1+u+sqrt u*z≤W := by dsimp [W,roomSum]; linarith
  have hsp : log (span Q R) ≤ J*W := hspan.trans (mul_le_mul_of_nonneg_left hwbase hJ)
  constructor
  · have h := (cutoff_bounds (Q:=Q) (r:=R) hn hQ (by linarith : 0≤L)).2.2
    nlinarith only [h,hsp,hwl,hw1,hwu,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200)]
  · intro i hi hk
    have h := (date_room hQ hL hk (show cutoff n Q R L≤n-i by omega)).2.2.2.2
    change log ((n-i:ℕ)/(stageT n Q R L i:ℝ))≤log 2+log (span Q R)+6*log (1+L) at h
    have ht : forecastCost (n-i) (stageT n Q R L i) u z ≤ (10+J)*W := by
      dsimp [forecastCost]; nlinarith only [h,hsp,hwc,hwl,hw1, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp only [travelScale]
    have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0≤exp 1*10^12)
    linarith only [hmul]

end LastIterate.Cross
