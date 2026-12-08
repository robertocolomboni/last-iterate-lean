module

public import LastIterate.Levels.Envelope

/-! The witness of an actual steep forecast visit lies in the closed
constraints that are known before the tracking interval to be charged. -/

public section
namespace LastIterate
open Set Real MeasureTheory

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

@[expose] def witnessPossibility (H : Set E) (F : E → ℝ) (Fstar η level z u : ℝ)
    (j a : ℕ) : Set E :=
  {v | ∃ q y g, SteepWitness H F Fstar η level z (2*u) j q y g ∧
    ‖q-v‖ ≤ 160*u*32^a*η*sqrt j ∧ ‖y-v‖ ≤ 160*u*32^a*η*sqrt j}

theorem steep_visit_witness (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {n N j m : ℕ} (hN : 16≤N) (hNj : N≤j) (hjN : j<2*N)
    (hm : steepLag j m≤n) (hlast : n<steepLag j (m+1)) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    (w : Ω) {z level : ℝ} (hz : 0≤z) (hsteep : z≤midpointSlope o hη N (W (n-N) w))
    (hvisit : forecastValue o hη W n (n-N) w ∈ Icc level (level+2)) :
    let U := scaleEnvelope o hη W n j m w
    let q := o.orbit η hη (W (n-N) w) N
    ∃ y g, SteepWitness H (populationRisk μ loss) (optimalRisk H μ loss) η level z U j q y g ∧
      ‖q-scaleForecast o hη W n j 0 w‖ ≤ η*sqrt j*U := by
  intro U q
  let s := n-j
  let i := j-N
  let X := (W s w:E)
  let Y := (W (n-N) w:E)
  have hj : 0<j := by omega
  have hjn : j≤n := (show j≤steepLag j m from by
    simpa [steepLag] using (steepLag_mono j) (Nat.zero_le m)).trans hm
  have hi : i≤j/2 := by dsimp [i];omega
  have hsi : s+i=n-N := by dsimp [s,i];omega
  have hroot := sqrt_pos.mpr (Nat.cast_pos.mpr hj : 0<(j:ℝ))
  have hU : 0≤U := scaleEnvelope_nonneg o hη W n j m w
  have hR := scale_initial_residual o hη W hj hm hlast hdiam w
  simp only [scaleResidual,steepLag,pow_zero,one_mul,scaledResidual] at hR
  change o.proxDisplacement (j*η) X/(η*sqrt j) ≤ 2*U at hR
  have hr := (div_le_iff₀ (mul_pos hη hroot)).mp hR
  have he := scaleError_le o hη W n j m (a := 0) (Nat.zero_le _) w
  change trackingError o hη W s (j/2) w/(η*sqrt j) ≤ U*2^(0-1:ℕ) at he
  simp only [Nat.zero_sub,pow_zero,mul_one] at he
  have he' := (div_le_iff₀ (mul_pos hη hroot)).mp he
  have hd := (trackingError_ge_iff o hη W s (j/2) w _).mpr ⟨i,hi,le_rfl⟩
  rw [hsi] at hd
  change ‖Y-o.orbit η hη X i‖ ≤ _ at hd
  have hE := hd.trans he'
  have horb := (o.orbit_est hη (W s w).2 hj).1 i (by dsimp [i];omega)
  rw [← o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hj) hη)] at horb
  change ‖o.orbit η hη X i-X‖≤3*o.proxDisplacement (j*η) X at horb
  have hmov := norm_sub_le_norm_sub_add_norm_sub Y (o.orbit η hη X i) X
  have ht := mul_pos (Nat.cast_pos.mpr (show 0<N by omega) : 0<(N:ℝ)) hη
  have hres := o.proxDisplacement_le_add_dist ht Y X
  have hmon := o.proxDisplacement_mono ht (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNj) hη.le) X
  have hcap : o.proxDisplacement (N*η) Y≤13*η*sqrt j*U := by
    nlinarith only [hres,hmon,hmov,horb,hr,hE,mul_nonneg (mul_pos hη hroot).le hU]
  have hv : (populationRisk μ loss q-optimalRisk H μ loss)/η∈Icc level (level+2) := by
    simpa only [forecastValue,excessRisk,show n-(n-N)=N by omega,q] using hvisit
  have H := o.steep_orbit_witness hη (W (n-N) w).2 hN hNj hjN hz hU hcap hsteep hv
  refine ⟨_,_,H,?_⟩
  have hq := (o.orbit_contraction hη Y (o.orbit η hη X i) N).trans hE
  rw [o.orbit_shift,show i+N=j by dsimp [i];omega,mul_comm U] at hq
  simpa only [q,scaleForecast,steepLag,pow_zero,one_mul] using hq

theorem steep_visit_possible_at_scale (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {n N j m a : ℕ} (hN : 16≤N) (hNj : N≤j) (hjN : j<2*N)
    (hm : steepLag j m≤n) (hlast : n<steepLag j (m+1)) (ha : a≤m)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (w : Ω) {z level u : ℝ} (hz : 0≤z)
    (hsteep : z≤midpointSlope o hη N (W (n-N) w))
    (hvisit : forecastValue o hη W n (n-N) w∈Icc level (level+2))
    (hbin : scaleEnvelope o hη W n j m w≤2*u) :
    z ≤ 624*scaleEnvelope o hη W n j m w ∧
      scaleForecast o hη W n j a w ∈
        witnessPossibility H (populationRisk μ loss) (optimalRisk H μ loss) η level z u j a := by
  let U := scaleEnvelope o hη W n j m w
  let q := o.orbit η hη (W (n-N) w) N
  let d := η*sqrt j
  have hj : 0<j := by omega
  have hroot := sqrt_pos.mpr (Nat.cast_pos.mpr hj : 0<(j:ℝ))
  have hU : 0≤U := scaleEnvelope_nonneg o hη W n j m w
  have hu : 0≤u := by linarith only [hU,hbin]
  have hd : 0≤d := (mul_pos hη hroot).le
  obtain ⟨y,g,hw,hq⟩ := steep_visit_witness o hη W hN hNj hjN hm hlast hdiam w hz hsteep hvisit
  change SteepWitness _ _ _ _ _ _ U j q y g at hw
  refine ⟨(div_le_div_iff_of_pos_right hroot).mp (hw.norm_lower.trans hw.norm_upper),q,y,g,?_,?_,?_⟩
  · refine ⟨hw.q_mem,hw.y_mem,hw.support,hw.norm_lower,hw.norm_upper.trans ?_,
      hw.separation.trans ?_,hw.forecast_level,hw.drop_lower,hw.drop_upper.trans ?_⟩
    · gcongr
    · gcongr
    · gcongr
  all_goals
    have htravel := scale_forecast_travel o hη W hj hm ha w
    let v := fun t ↦ scaleForecast o hη W n j t w
    change ‖v a-v 0‖ ≤ d*U*32^a at htravel
    change ‖q-v 0‖ ≤ d*U at hq
    rw [norm_sub_rev] at htravel
    have h₁ := norm_sub_le_norm_sub_add_norm_sub q (v 0) (v a)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub y q (v a)
    rw [norm_sub_rev y q] at h₂
    have hp : (1:ℝ)≤32^a := one_le_pow₀ (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left hbin hd
    have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0≤(32:ℝ)^a by positivity)
    have h₅ := le_mul_of_one_le_right (mul_nonneg hd hu) hp
    have h₆ : ‖q-y‖≤78*d*U := by simpa [d,mul_assoc] using hw.separation
    change _ ≤ 160*u*32^a*η*sqrt j
    rw [show 160*u*32^a*η*sqrt j=160*(d*u)*32^a by dsimp [d];ring]
    linarith only [h₁,h₂,hq,htravel,h₃,h₄,h₅,h₆,mul_nonneg (mul_nonneg hd hu) (show 0≤(32:ℝ)^a by positivity)]

end LastIterate
