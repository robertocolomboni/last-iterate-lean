module
public import LastIterate.Cross.SplitBudget
public import LastIterate.Cross.NumericalProbability
public import LastIterate.Cross.NumericalTravel

/-! All deterministic parameters are fixed before the learner runs.
The row coefficient is chosen before the moment order, which precedes
the small slope-to-gap ratio and the final level multiplier. -/
@[expose] public section
namespace LastIterate.Cross
open Set Real

theorem numerical_config {c C γ : ℝ} {Q : ℕ} (hc : 0<c) (hC : 0≤C) (hγ : 0<γ) (hQ : 0<Q) :
    ∃ K : ℝ, 0<K ∧ ∀ (d n : ℕ), 0<d → 0<n → ∀ A δ : ℝ, 0<δ → δ<1 →
      ∃ L : ℝ, 4*L≤K*(A^2+(d:ℝ)^2+d*sqrt d*log (exp 1*d/δ)) ∧
        Nonempty (NumericalConfig n d Q c C γ A L δ) := by
  classical
  let T := rowCoefficient c C
  obtain ⟨hT,hCT,hcT⟩ := row_coefficient_facts hc hC
  change 1≤T at hT
  let J := travelBase T Q
  have hJ : 0≤J := by
    have hq := log_nonneg (Nat.one_le_cast.mpr hQ : (1:ℝ)≤Q)
    dsimp [J,travelBase]; positivity
  let V := travelScale J
  have hV : 0≤V := by dsimp [V,travelScale]; positivity
  let B := 4*(exp 1*4380000)
  have hB : 1≤B := by dsimp [B]; linarith only [Real.add_one_le_exp (1:ℝ)]
  let caps : Finset ℝ := {10^16,2+C*(2*T+2),1600000000000000*(212+2*J),B^2,B,
    2+V+C,C*(V+1)/γ}
  obtain ⟨M,hM⟩ := caps.finite_toSet.bddAbove
  have hm : (10:ℝ)^16≤M := hM (show (10:ℝ)^16∈caps by simp [caps])
  have hm1 : 1≤M := by linarith
  have hMprob : 2+C*(2*T+2)≤M := hM (show _∈caps by simp [caps])
  have hMcut : 1600000000000000*(212+2*J)≤M := hM (show _∈caps by simp [caps])
  have hMsq : B^2≤M := hM (show _∈caps by simp [caps])
  have hMbase : B≤M := hM (show _∈caps by simp [caps])
  have hMvar : 2+V+C≤M := hM (show _∈caps by simp [caps])
  have hMcap : C*(V+1)/γ≤M := hM (show _∈caps by simp [caps])
  obtain ⟨C₀,hC₀,hcal⟩ := comparison_calibration hm1
  refine ⟨404*C₀,by positivity,?_⟩
  intro d n hd hn A δ hδ hδ1
  let s := confidenceLog d δ
  have hd' : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hd₀ : (0:ℝ)<d := Nat.cast_pos.mpr hd
  obtain ⟨hs,he,hδe,hlog⟩ := confidence_log_facts hd' hδ hδ1
  change 1≤s at hs
  have hδe' : exp (-s)≤δ/(250*d) := confidenceLog_budget hd₀ hδ
  change s≤101*log (exp 1*d/δ) at hlog
  let R := rowCount T d s
  have hRlo : T*((d:ℝ)+s)≤R := Nat.le_ceil _
  have hR : 0<R := Nat.ceil_pos.mpr (by positivity)
  let r := R-1
  have hr : r+1=R := by dsimp [r];omega
  have hRhi : (R:ℝ)≤T*(d+s)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  let L := pacLevel C₀ A d s
  let h := spacing L d
  let u := M*s
  let z := h/(1000*M*sqrt u)
  let W := roomSum d s L u z
  obtain ⟨hL,hh,hzL,hzmin,hzz,hroom,hangle,hA⟩ := hcal A d s hd' hs
  change 8*M*W≤h at hroom
  change 1≤L at hL
  change M*(1+A^2)≤L at hA
  change M*(1+sqrt d)≤z at hzmin
  change M*((d:ℝ)+s)≤z^2 at hzz
  change 16*(M*sqrt u)^2/h ≤ 1/(8*sqrt d) at hangle
  have hmpos := zero_lt_one.trans_le hm1
  have hU : M≤u := le_mul_of_one_le_right hmpos.le hs
  have hu : 2≤u := by linarith only [hm,hU]
  have hz : 0≤z := (mul_nonneg hmpos.le (by positivity)).trans hzmin
  have hRT : 1≤sqrt (d:ℝ) := by simpa using sqrt_le_sqrt hd'
  have hden : (0:ℝ)<6*d+1 := by positivity
  have hheight : h*(6*d+1)=L := div_mul_cancel₀ _ hden.ne'
  have hhL : h≤L := div_le_self (zero_le_one.trans hL) (by linarith : (1:ℝ)≤6*d+1)
  have hlogL : 0≤log (1+L) := log_nonneg (by linarith)
  have hW : 1≤W := by dsimp [W,roomSum]; nlinarith only [hd',hs,hu,hlogL,mul_nonneg (sqrt_nonneg u) hz]
  have hWu : u≤W := by dsimp [W,roomSum]; nlinarith only [hd',hs,hlogL,mul_nonneg (sqrt_nonneg u) hz]
  have hWs : s≤W := by dsimp [W,roomSum]; nlinarith only [hd',hu,hlogL,mul_nonneg (sqrt_nonneg u) hz]
  have hW0 := zero_le_one.trans hW
  have hSL : 10^12*s≤L := by
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [hm] : (10:ℝ)^12≤M) (zero_le_one.trans hs),
      mul_le_mul_of_nonneg_left hWs hmpos.le,hroom,hhL,mul_nonneg hmpos.le hW0]
  have hSZ : 10^13*s≤z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [hm] : (10:ℝ)^13≤M) (zero_le_one.trans hs),
      mul_nonneg hmpos.le hd₀.le,hzz]
  have hLbig : (10:ℝ)^16 ≤ L := by nlinarith only [hm,hA,mul_nonneg hmpos.le (sq_nonneg A)]
  obtain ⟨hcut,htravel⟩ := travel_bounds hn hQ hT hd hs hRhi hL (by linarith only [hu] : 0≤u) hz
  change 1+log (cutoff n Q R L)+2*u ≤ (212+2*J)*W at hcut
  have hfinal : 4*L≤404*C₀*(A^2+(d:ℝ)^2+d*sqrt d*log (exp 1*d/δ)) := by
    dsimp [L,pacLevel]
    have h₁ := mul_le_mul_of_nonneg_left hlog (mul_nonneg hd₀.le (sqrt_nonneg (d:ℝ)))
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hC₀.le,mul_nonneg hC₀.le (sq_nonneg A),
      mul_nonneg hC₀.le (sq_nonneg (d:ℝ))]
  have hlocalangle : 16*(B*sqrt u)^2/h≤1/(8*sqrt (d:ℝ)) := by
    have hnum := mul_le_mul_of_nonneg_right hMbase (sqrt_nonneg u)
    have hsq := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hB) (sqrt_nonneg u)) hnum 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (show (0:ℝ)≤16 by norm_num)) hh.le).trans hangle
  refine ⟨L,hfinal,⟨⟨r,h,z,u,V*W,hL,hh,mul_nonneg hV hW0,hu,hzL,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hlocalangle⟩⟩⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hm]) (by positivity)).trans hzmin
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hm]) (by positivity)).trans hA
  · rw [hr]
    have hsmall := mul_le_mul_of_nonneg_right hMcut hW0
    have hAA := mul_le_mul_of_nonneg_right (show 3200000000000000≤M by linarith only [hm]) (sq_nonneg A)
    nlinarith only [hcut,hsmall,hAA,hA,hroom,hhL,hmpos.le,mul_nonneg hmpos.le hW0]
  · push_cast; nlinarith only [hheight,hh.le]
  · rw [hr]; push_cast
    have h₁ := mul_le_mul_of_nonneg_right (show 10*C≤T from hCT) hd₀.le
    have h₂ := mul_le_mul_of_nonneg_left hd' hC
    nlinarith only [hRlo,h₁,h₂,mul_nonneg (zero_le_one.trans hT) (zero_le_one.trans hs)]
  · rw [hr]; exact htravel
  · change 8*(B*sqrt u)^2≤h
    rw [mul_pow,sq_sqrt (by linarith only [hu] : 0≤u)]
    nlinarith only [mul_le_mul_of_nonneg_right hMsq (by linarith only [hu] : 0≤u),
      mul_le_mul_of_nonneg_left hWu hmpos.le,hroom]
  · have hLo : 16*sqrt d≤L := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 16≤M by linarith only [hm]) (sqrt_nonneg (d:ℝ)),hzmin,hzL,hmpos.le]
    have hfirst : 2/L≤1/(8*sqrt d) := (div_le_div_iff₀ (zero_lt_one.trans_le hL) (by positivity)).mpr (by linarith)
    change 2/L+16*(B*sqrt u)^2/h ≤ _
    refine (add_le_add hfirst hlocalangle).trans_eq ?_; ring
  · change 1≤B*sqrt u
    exact one_le_mul_of_one_le_of_one_le hB (by simpa using sqrt_le_sqrt (show 1≤u by linarith))
  · linarith only [hLbig,hhL]
  · have h₁ := mul_le_mul_of_nonneg_right hMvar hW0
    nlinarith only [h₁,hroom,hW,mul_nonneg hC hW0,hh.le]
  · apply (div_le_iff₀ hγ).mpr
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hMcap) hW0
    have h₂ := mul_le_mul_of_nonneg_left hWu hC
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hroom hγ.le]
  · nlinarith only [mul_le_mul_of_nonneg_right hMvar hW0,hroom,hW,mul_le_mul_of_nonneg_left hWu hC,hh.le]
  · dsimp only; rw [hr]; push_cast
    exact numerical_prob hc hC hd' hs he hδe hT hcT hMprob hSL hSZ
  · dsimp only; rw [hr]; push_cast
    exact numerical_split hc hC hd' hs he hδe' hT hcT hMprob hSL hSZ

end LastIterate.Cross
