module

public import LastIterate.Forecast.Midpoint

/-! Deterministic witnesses extracted from the actual proximal trajectory
of a steep visit. -/

public section
namespace LastIterate
open Set Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ} {η : ℝ}

/-- The closed witness constraints used in the charging event. All
constants are fixed once, and the norm lower bound is strictly useful
whenever z>0. -/
structure SteepWitness (H : Set E) (F : E → ℝ) (Fstar η level z U : ℝ) (j : ℕ)
    (q y g : E) : Prop where
  q_mem : q∈H
  y_mem : y∈H
  support : RelativeSupport H F y g
  norm_lower : z/sqrt j ≤ ‖g‖
  norm_upper : ‖g‖ ≤ 624*U/sqrt j
  separation : ‖q-y‖ ≤ 78*η*sqrt j*U
  forecast_level : (F q-Fstar)/η ∈ Icc level (level+2)
  drop_lower : z^2/8 ≤ (F y-F q)/η
  drop_upper : (F y-F q)/η ≤ 48672*U^2

omit [ProperSpace E] in
/-- Every step up to date b moves by at least eta times the minimum
support norm at b, with no assertion about a choice of subgradients. -/
theorem ExactProximalRun.slope_le_early_step {W : ℕ → E} {N i b : ℕ}
    (h : ExactProximalRun H F W η N) (hη : 0<η) (hi : i<b) (hb : b≤N) :
    η*supportSlope H F (W b) ≤ ‖W (i+1)-W i‖ := by
  have hs := (h.step_support hη (show b-1<N by omega)).slope_le
  rw [Nat.sub_add_cancel (show 1≤b by omega),norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hη.le),
    norm_sub_rev] at hs
  have hd := h.step_lengths_antitone hη (i := i) (j := b-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (show 1≤b by omega)] at hd
  rw [← div_eq_inv_mul] at hs
  simpa [mul_comm] using ((le_div_iff₀ hη).mp hs).trans hd

omit [ProperSpace E] in
theorem ExactProximalRun.risk_drop_to_midpoint {W : ℕ → E} {N a b : ℕ}
    (h : ExactProximalRun H F W η N) (hη : 0<η) (hab : a≤b) (hb : b≤N) :
    ((b-a:ℕ):ℝ)*η*(supportSlope H F (W b))^2 ≤ F (W a)-F (W N) := by
  let L := supportSlope H F (W b)
  have hL : 0≤L := Metric.infDist_nonneg
  have hp (i : ℕ) (hi : i<b) : η*L^2 ≤ F (W i)-F (W (i+1)) := by
    have hs := pow_le_pow_left₀ (mul_nonneg hη.le hL) (h.slope_le_early_step hη hi hb) 2
    have hh := h.decrement hη (hi.trans_le hb)
    apply le_trans ?_ hh
    apply (le_div_iff₀ hη).mpr
    nlinarith only [hs]
  have H (r : ℕ) (hr : a+r≤b) : (r:ℝ)*η*L^2 ≤ F (W a)-F (W (a+r)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hd := hp (a+r) (by omega)
      have hprev := ih (by omega)
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [hd,hprev]
  have hs := H (b-a) (by omega)
  rw [Nat.add_sub_of_le hab] at hs
  linarith only [hs,h.values_antitone hη hb le_rfl]

/-- Extract the source witnesses at floor(N/4) and N, using the measured
steep midpoint and a bound on the starting residual. The support is the
actual previous proximal increment divided by eta. -/
theorem ProxObjective.steep_orbit_witness (o : ProxObjective H F) (hη : 0<η)
    {x : E} (hx : x∈H) {N j : ℕ} (hN : 16≤N) (hNj : N≤j) (hjN : j<2*N)
    {z U level Fstar : ℝ} (hz : 0≤z) (hU : 0≤U)
    (hres : o.proxDisplacement (N*η) x ≤ 13*η*sqrt j*U)
    (hsteep : z ≤ sqrt N*supportSlope H F (o.orbit η hη x (N/2)))
    (hvisit : (F (o.orbit η hη x N)-Fstar)/η ∈ Icc level (level+2)) :
    let Q := o.orbit η hη x
    let a := N/4
    let g := η⁻¹ • (Q (a-1)-Q a)
    SteepWitness H F Fstar η level z U j (Q N) (Q a) g := by
  intro Q a g
  let b := N/2
  let L := supportSlope H F (Q b)
  let R := o.proxDisplacement (N*η) x
  have hL : 0≤L := Metric.infDist_nonneg
  have ha : 0<a := by dsimp [a];omega
  have hb : a≤b := by dsimp [a,b];omega
  have hbN : b≤N := Nat.div_le_self ..
  have haN := hb.trans hbN
  have hn : 0<N := by omega
  have hj := hn.trans_le hNj
  have hηn := mul_pos (Nat.cast_pos.mpr hn : 0<(N:ℝ)) hη
  have hηa := mul_pos (Nat.cast_pos.mpr ha : 0<(a:ℝ)) hη
  have hroot := sqrt_pos.mpr (Nat.cast_pos.mpr hj : 0<(j:ℝ))
  have hr := o.orbit_run hη hx N
  have hg : RelativeSupport H F (Q a) g := by
    simpa only [a,g,Q,Nat.sub_add_cancel ha] using hr.step_support hη (show a-1<N by omega)
  have hgn : ‖g‖=‖Q a-Q (a-1)‖/η := by
    dsimp [g]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hη.le),norm_sub_rev,div_eq_inv_mul]
  have hlow : z/sqrt j ≤ ‖g‖ := by
    have hd := hr.slope_le_early_step hη (i := a-1) (b := b) (by omega) hbN
    rw [Nat.sub_add_cancel ha] at hd
    have hnorm : L ≤ ‖g‖ := by rw [hgn,le_div_iff₀ hη,mul_comm];exact hd
    have hroots := sqrt_le_sqrt (Nat.cast_le.mpr hNj : (N:ℝ)≤j)
    apply (div_le_iff₀ hroot).mpr
    exact hsteep.trans ((mul_le_mul hroots hnorm hL hroot.le).trans_eq (mul_comm ..))
  have hhigh : ‖g‖ ≤ 624*U/sqrt j := by
    have hstep := (o.orbit_est hη hx ha).2.1
    rw [← o.proxDisplacement_eq hηa] at hstep
    have hmono := o.proxDisplacement_mono hηa
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr haN) hη.le) x
    have hj16 : (j:ℝ) ≤ 16*a := by exact_mod_cast (show j≤16*a by dsimp [a];omega)
    rw [hgn]
    apply (div_le_div_iff₀ hη hroot).mpr
    have ha' : 0<(a:ℝ) := Nat.cast_pos.mpr ha
    have h1 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono.trans hres)
      (by norm_num : (0:ℝ)≤3)) ha'.le)
    have h2 := mul_le_mul_of_nonneg_right (hstep.trans h1) hroot.le
    change ‖Q a-Q (a-1)‖*sqrt j ≤ _ at h2
    refine h2.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ ha']
    nlinarith only [mul_le_mul_of_nonneg_right hj16 (mul_nonneg hη.le hU),
      congrArg (fun t : ℝ ↦ 39*(η*U)*t) (sq_sqrt (Nat.cast_nonneg j))]
  have hdist : ‖Q N-Q a‖ ≤ 78*η*sqrt j*U := by
    have he := (o.orbit_est hη hx hn).1
    rw [← o.proxDisplacement_eq hηn] at he
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (Q N) x (Q a)
    rw [norm_sub_rev x (Q a)] at h₂
    change ∀ i≤N, ‖Q i-x‖≤3*R at he
    change R≤13*η*sqrt j*U at hres
    linarith only [h₂,he N le_rfl,he a haN,hres]
  have hdrop : z^2/8 ≤ (F (Q a)-F (Q N))/η := by
    have hs := hr.risk_drop_to_midpoint hη hb hbN
    change ((b-a:ℕ):ℝ)*η*L^2 ≤ F (Q a)-F (Q N) at hs
    have hstep : (N:ℝ) ≤ 8*(b-a:ℕ) := by exact_mod_cast (show N≤8*(b-a) by dsimp [a,b];omega)
    have hz2 := pow_le_pow_left₀ hz hsteep 2
    change z^2 ≤ (sqrt N*L)^2 at hz2
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg N)] at hz2
    apply (le_div_iff₀ hη).mpr
    nlinarith only [hs,mul_le_mul_of_nonneg_right hz2 hη.le,
      mul_le_mul_of_nonneg_right hstep (mul_nonneg hη.le (sq_nonneg L))]
  refine ⟨hr.feasible _ le_rfl,hr.feasible _ haN,hg,hlow,hhigh,hdist,hvisit,hdrop,?_⟩
  have hval := o.value_sub_le_slope (hr.feasible a haN) (hr.feasible N le_rfl)
  change F (Q a)-F (Q N) ≤ supportSlope H F (Q a)*‖Q a-Q N‖ at hval
  rw [norm_sub_rev] at hval
  apply (div_le_iff₀ hη).mpr
  refine hval.trans ((mul_le_mul (hg.slope_le.trans hhigh) hdist (norm_nonneg _) (by positivity)).trans_eq ?_)
  field_simp [hroot.ne']
  ring

end LastIterate
