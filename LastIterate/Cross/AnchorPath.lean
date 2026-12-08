module

public import LastIterate.Cross.StagePanel

/-! On one genuine variation/motion good event the entire comparison
interval is controlled, including all panel test dates and the actual
next commitment center's slope and distance from the terminal point. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory ProbabilityTheory Real Panel

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

theorem within_variation (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (W : ℕ → Ω → H)
    (n s t : ℕ) {a : ℕ} (hs : s≤a) (ha : a≤n-t) (w : Ω) :
    |forecastValue o hη W n a w-forecastValue o hη W n s w|≤forecastVariation o hη W n s (n-s-t) w := by
  have h := Finset.le_sup' (s := Finset.range (n-s-t+1)) (b := a-s) (fun j ↦
    |forecastValue o hη W n (s+j) w-forecastValue o hη W n s w|) (Finset.mem_range.mpr (by omega))
  rwa [show s+(a-s)=a by omega] at h

theorem stage_variation (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (W : ℕ → Ω → H)
    {n s Q r : ℕ} {L v : ℝ} (hQ : 0<Q) (hL : 1≤L) (hk : cutoff n Q r L<n) (hs : s≤n-cutoff n Q r L)
    (w : Ω) (hv : forecastVariation o hη W n s (n-s-stageT n Q r L s) w≤v) :
    (∀ a,s≤a → a≤stageClose n Q r L s → |forecastValue o hη W n a w-forecastValue o hη W n s w|≤v) ∧
    PanelVariation (fun a ↦ forecastValue o hη W n a w) n s (stageJ n L s)
      (fun b : Fin r ↦ 2*(stageT n Q r L s*Q^b.val)) v := by
  obtain ⟨ht,htJ,hh,hs₁,hc,_,_,hT,_,_⟩ := stage_dates hQ hL hk hs
  have hall := fun a (h₁ : s≤a) (h₂ : a≤stageClose n Q r L s) ↦ (within_variation o hη W n s _ h₁ h₂ w).trans hv
  refine ⟨hall, hall _ hs₁ hc,fun b ↦ hall _ ?_ ?_⟩
  · have := hT b
    dsimp only
    omega
  · apply Nat.sub_le_sub_left
    have hp := Nat.le_mul_of_pos_right (stageT n Q r L s) (pow_pos hQ b.val)
    dsimp only
    omega

theorem anchor_geometry {F : E → ℝ} (o : ProxObjective H F) (hη : 0<η) (W : ℕ → Ω → H)
    {n J : ℕ} (hJ : 0<J) (hJn : J≤n) {u K : ℝ} (hK : 0≤K) (w : Ω)
    (hm : panelMotion o η W (n-J) J w≤K*η*sqrt (J*u)) :
    let q := o.feasibleOrbit hη J (W (n-J) w)
    let B := 4*K*sqrt u
    supportSlope H F q≤B/sqrt J ∧ ‖(W n w:E)-q‖≤B*η*sqrt J := by
  intro q B
  obtain ⟨hr,hw⟩ := panelMotion_bounds o hη W (n-J) hJ w hm
  have hw' := hw J le_rfl
  rw [show n-J+J=n by omega] at hw'
  have horb := o.orbit_est hη (W (n-J) w).2 hJ
  have hdist := horb.1 J le_rfl
  have hs := horb.2.2
  change ‖(q:E)-W (n-J) w‖≤3*‖_ - _‖ at hdist
  change supportSlope H F q≤3*‖_ - _‖/((J:ℝ)*η) at hs
  rw [← o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hJ) hη)] at hdist hs
  rw [sqrt_mul (Nat.cast_nonneg J)] at hr hw'
  have ha := mul_le_mul_of_nonneg_left hr (by norm_num : 0≤(3:ℝ))
  have hjr : (0:ℝ)<J := Nat.cast_pos.mpr hJ
  have hjs := sqrt_pos.mpr hjr
  constructor
  · refine hs.trans ((div_le_div_iff₀ (mul_pos hjr hη) hjs).mpr ?_)
    have hh := mul_le_mul_of_nonneg_right ha hjs.le
    dsimp only [B]
    have he : 3*(K*η*(sqrt J*sqrt u))*sqrt J=3*K*sqrt u*((J:ℝ)*η) := by
      linear_combination (3*K*η*sqrt u)*sq_sqrt hjr.le
    exact hh.trans (he.le.trans (by gcongr; norm_num))
  · have htri := dist_triangle (W n w:E) (W (n-J) w:E) (q:E)
    simp only [dist_eq_norm] at htri
    rw [norm_sub_rev (W (n-J) w:E) (q:E)] at htri
    dsimp only [B]
    linarith only [htri,hw',hdist,ha]

end LastIterate.Cross

