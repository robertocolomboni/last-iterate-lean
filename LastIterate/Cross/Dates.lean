module

public import LastIterate.Cross.FirstCrossing

/-! Calibrate the actual rounded dates in cross:pac, taking a=6:
6 log(2)/log(36)>1. No assumption about the availability of lag
intervals once a comparison starts. -/

public section
namespace LastIterate.Cross
open Real

@[expose] def span (Q r : ℕ) : ℕ := 8*Q^(r+1)
@[expose] noncomputable def cutoff (n Q r : ℕ) (L : ℝ) : ℕ :=
  min n ⌈100*(span Q r:ℝ)^2*(1+L)^7⌉₊
@[expose] noncomputable def largeLag (N : ℕ) (L : ℝ) : ℕ := ⌊(N:ℝ)/(1+L)^6⌋₊
@[expose] def smallLag (J Q r : ℕ) : ℕ := J/(2*Q^(r-1))

theorem six_lookBeta : 1<6*lookBeta := by
  have h := log_lt_log (by norm_num : 0<(36:ℝ)) (by norm_num : (36:ℝ)<2^6)
  rw [log_pow] at h
  dsimp only [lookBeta]
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ (log_pos (by norm_num))).mpr
  norm_num at h ⊢
  linarith only [h]

theorem cutoff_bounds {n Q r : ℕ} {L : ℝ} (hn : 0<n) (hQ : 1≤Q) (hL : 0≤L) :
    0<cutoff n Q r L ∧ cutoff n Q r L≤n ∧
      log (cutoff n Q r L) ≤ log 200+2*log (span Q r)+7*log (1+L) := by
  let Λ := span Q r
  let v := 100*(Λ:ℝ)^2*(1+L)^7
  have hΛ : 0<Λ := Nat.mul_pos (by decide) (pow_pos hQ _)
  have hΛ' : (1:ℝ)≤Λ := Nat.one_le_cast.mpr hΛ
  have hL' : (1:ℝ)≤1+L := by linarith
  have hv : 1≤v := by
    have hp := one_le_pow₀ hΛ' (n := 2)
    have hq := one_le_pow₀ hL' (n := 7)
    dsimp [v]
    nlinarith only [one_le_mul_of_one_le_of_one_le hp hq]
  have hk : 0<cutoff n Q r L := lt_min hn (Nat.ceil_pos.mpr (zero_lt_one.trans_le hv))
  refine ⟨hk,min_le_left ..,?_⟩
  have hceil : ((⌈v⌉₊:ℕ):ℝ)<v+1 := Nat.ceil_lt_add_one (zero_le_one.trans hv)
  have hle : (cutoff n Q r L:ℝ)≤(⌈v⌉₊:ℕ) := Nat.cast_le.mpr (min_le_right ..)
  have h2 : (cutoff n Q r L:ℝ)≤200*(Λ:ℝ)^2*(1+L)^7 := by
    rw [show 200*(Λ:ℝ)^2*(1+L)^7=2*v by dsimp [v];ring]
    linarith only [hle,hceil,hv]
  refine (log_le_log (Nat.cast_pos.mpr hk) h2).trans_eq ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow]
  norm_num [Λ]

theorem date_room {n Q r N : ℕ} {L : ℝ} (hQ : 1≤Q) (hL : 1≤L)
    (hk : cutoff n Q r L<n) (hN : cutoff n Q r L≤N) :
    let J := largeLag N L
    let t := smallLag J Q r
    0<t ∧ 2*t*Q^(r-1)≤J ∧ 2*J≤N ∧ (J:ℝ)≤span Q r*t ∧
      log ((N:ℝ)/t)≤log 2+log (span Q r)+6*log (1+L) := by
  intro J t
  let Λ := span Q r
  let B := 2*Q^(r-1)
  let D := (1+L)^6
  have hΛ : 1≤Λ := Nat.mul_pos (by decide) (pow_pos hQ _)
  have hΛr : (1:ℝ)≤Λ := Nat.one_le_cast.mpr hΛ
  have hB : 0<B := Nat.mul_pos (by decide) (pow_pos hQ _)
  have hBL : 2*B≤Λ := by
    have hh := Nat.pow_le_pow_right hQ (show r-1≤r+1 by omega)
    dsimp [B,Λ,span];omega
  have hL' : 2≤1+L := by linarith
  have hd : 2≤D := (le_self_pow₀ (by linarith : 1≤1+L) (by decide : (6:ℕ)≠0)).trans' hL'
  have hd' : 0<D := by linarith
  have hN' : 100*(Λ:ℝ)^2*(1+L)^7≤N := by
    apply (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    dsimp only [cutoff] at hk hN
    dsimp only [Λ]
    omega
  have hscale : (Λ:ℝ)≤(N:ℝ)/D := by
    apply (le_div_iff₀ hd').mpr
    rw [pow_succ] at hN'
    change 100*(Λ:ℝ)^2*(D*(1+L))≤N at hN'
    have h₁ : (Λ:ℝ)≤100*(Λ:ℝ)^2 := by nlinarith only [hΛr,sq_nonneg ((Λ:ℝ)-1)]
    have h₂ := mul_le_mul_of_nonneg_right h₁ hd'.le
    have h₃ : 100*(Λ:ℝ)^2*D ≤ 100*(Λ:ℝ)^2*D*(1+L) := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith only [hN',h₂,h₃]
  have hJΛ : Λ≤J := Nat.le_floor hscale
  have hJ : 0<J := hΛ.trans hJΛ
  have ht : 0<t := (Nat.div_pos (by omega : B≤J) hB)
  have hmin : t*B≤J := Nat.div_mul_le_self .. 
  have hrem : J<(t+1)*B := by rw [mul_comm];exact Nat.lt_mul_div_succ J hB
  have hspan : J≤Λ*t := by
    have ht' : t+1≤2*t := by omega
    have hh := Nat.mul_le_mul_right B ht'
    have hh' := Nat.mul_le_mul_right t hBL
    nlinarith only [hrem,hh,hh']
  have hfloor : (J:ℝ)≤(N:ℝ)/D := Nat.floor_le (by positivity)
  have hhalf : 2*J≤N := by
    have hjr := (le_div_iff₀ hd').mp hfloor
    have hh := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg J)
    exact_mod_cast (by linarith only [hjr,hh] : 2*(J:ℝ)≤N)
  refine ⟨ht,by simpa [B,mul_left_comm,mul_assoc,mul_comm] using hmin,hhalf,by exact_mod_cast hspan,?_⟩
  have hfrac : (N:ℝ)/D < (J:ℝ)+1 := Nat.lt_floor_add_one _
  have hjr : (1:ℝ)≤J := Nat.one_le_cast.mpr hJ
  have hl : (N:ℝ)/t≤2*(Λ:ℝ)*D := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr ht)).mpr
    have h₁ := (div_le_iff₀ hd').mp (show (N:ℝ)/D≤2*J by linarith only [hfrac,hjr])
    have h₂ := mul_le_mul_of_nonneg_right (show (J:ℝ)≤Λ*t by exact_mod_cast hspan) hd'.le
    linarith only [h₁,h₂]
  refine (log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr ht)) hl).trans_eq ?_
  dsimp only [D]
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  norm_num [Λ]

/-- At every sampled lag the decaying midpoint-slope term is bounded by
two, even though the fixed admissible slope threshold can grow with L. -/
theorem damped_slope {N j : ℕ} {z L : ℝ} (hN : 0<N) (hj : j≤largeLag N L)
    (hL : 0≤L) (hzL : z≤L) : (2*(j:ℝ)/N)^lookBeta*z≤2 := by
  let D := (1+L)^6
  have hbase : 1≤1+L := by linarith
  have hD : 0<D := by dsimp [D];positivity
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hfloor : (j:ℝ)≤(N:ℝ)/D := (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  have hf := (le_div_iff₀ hD).mp hfloor
  have hr : 2*(j:ℝ)/N≤2/D := (div_le_div_iff₀ hn hD).mpr (by linarith only [hf])
  have hp := rpow_le_rpow (by positivity) hr lookBeta_pos.le
  rw [div_rpow (by norm_num) hD.le] at hp
  have h₂ : (2:ℝ)^lookBeta≤2 := by simpa using rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) lookBeta_le_one
  have hd : 1+L≤D^lookBeta := by
    dsimp only [D]
    rw [← rpow_natCast_mul (by linarith : 0≤1+L)]
    simpa using rpow_le_rpow_of_exponent_le hbase six_lookBeta.le
  have hp' := (le_div_iff₀ (rpow_pos_of_pos hD _)).mp hp
  have hz' : z≤D^lookBeta := (by linarith only [hzL] : z≤1+L).trans hd
  exact (mul_le_mul_of_nonneg_left hz' (rpow_nonneg (by positivity) _)).trans (hp'.trans h₂)

end LastIterate.Cross
