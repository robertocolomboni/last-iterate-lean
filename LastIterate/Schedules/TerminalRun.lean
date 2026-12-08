module
public import LastIterate.Schedules.Consequences
import all LastIterate.Schedules.Walk
import all LastIterate.Schedules.Coupling
import all LastIterate.Lower.SmallStep
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Schedules.TerminalRun
open Set MeasureTheory Filter
open SmallStep
noncomputable abbrev loss (w : ℝ) (z : Bool) := Signs.sign z * w / 2
noncomputable abbrev P (n : ℕ) := Measure.pi (fun _ : Fin n ↦ coin)
noncomputable abbrev W (z : ℕ → Bool) : ℕ → ℝ :=
  walk 1 0 (fun t ↦ 1/(2*Real.sqrt (t+1:ℕ))) (fun t ↦ !(z t))
noncomputable abbrev out {n : ℕ} (z : Fin n → Bool) := W (readSign z) n
noncomputable abbrev gain (w : ℝ) := excessRisk (Icc 0 1) coin loss w
theorem risk (w : ℝ) : populationRisk coin loss w=w/4 := by
  have he : loss = signedLoss (1/2) := by funext y b; cases b <;> simp [loss,Signs.sign,signedLoss,signedSlope] <;> ring
  rw [he,coin_risk]; ring
theorem gap (w : ℝ) : gain w=w/4 := by
  have hm : IsMinOn (populationRisk coin loss) (Icc 0 1) 0 := isMinOn_iff.mpr
    (fun y hy ↦ by rw [risk,risk]; linarith [hy.1])
  rw [gain,excessRisk,optimalRisk_eq_of_min (show (0:ℝ)∈Icc 0 1 by norm_num) hm,risk,risk]; ring
theorem update (z : ℕ → Bool) (i : ℕ) :
    W z (i+1) = clip 1 (W z i-(1/Real.sqrt (i+1:ℕ))*(Signs.sign (z i)/2)) := by
  change clip 1 (W z i+_*Signs.sign (!(z i))) = _
  rw [sign_flip]; congr 1; ring
theorem on_suffix {n a k : ℕ} (hk : a+k≤n) (z : ℕ → Bool) (hz : ∀ j<k,z (a+j)=false) :
    min 1 ((k:ℝ)/(2*Real.sqrt n)) ≤ W z (a+k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_div,min_eq_right zero_le_one,Nat.add_zero]
    exact (walk_mem (D:=1) (x:=0) (by norm_num) _ _ a).1
  | succ k ih =>
    have hi := ih (by omega) (fun j hj ↦ hz j (by omega))
    have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hs : 0<Real.sqrt (a+k+1:ℕ) := Real.sqrt_pos.mpr (by positivity)
    have ht : Real.sqrt (a+k+1:ℕ)≤Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hk)
    have hh := one_div_le_one_div_of_le hs ht
    rw [show a+(k+1)=(a+k)+1 by omega,update,hz k (by omega),Nat.cast_succ]
    simp only [Signs.sign,Bool.false_eq_true,↓reduceIte]
    apply le_min _ (min_le_left ..)
    apply le_trans _ (le_max_left ..)
    rcases le_total 1 ((k:ℝ)/(2*Real.sqrt n)) with h|h
    · rw [min_eq_left h] at hi
      exact (min_le_left ..).trans (by linarith only [hi,div_nonneg zero_le_one hs.le] )
    · rw [min_eq_right h] at hi
      apply (min_le_right ..).trans
      rw [add_div]; linarith only [hi,hh,show 1/(2*Real.sqrt n)=(1/Real.sqrt n)/2 by ring]

noncomputable abbrev event (n k : ℕ) (hk : k≤n) := tailEvent (fun t (z : Fin n → Bool) ↦ readSign z t) n k hk
theorem event_mass (n k : ℕ) (hk : k≤n) : (P n).real (event n k hk)=(1/4:ℝ)^k := by
  apply tail_probability (fun i hi ↦ measurable_of_finite _) _ _ k hk
  · simpa only [readSign,Fin.is_lt,↓reduceDIte] using (canonical_iid n).1
  · intro i hi; simpa only [readSign,hi,↓reduceDIte] using (canonical_iid n).2 ⟨i,hi⟩
theorem terminal_run (n k : ℕ) (hk : k≤n) :
    (1/4:ℝ)^k ≤ (P n).real {z | min 1 ((k:ℝ)/(2*Real.sqrt n))/4 ≤ gain (out z)} := by
  rw [← event_mass n k hk]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  have h := on_suffix (show n-k+k≤n by omega) (readSign z) (tail_member hz)
  rw [Nat.sub_add_cancel hk] at h
  change _ ≤ gain (out z)
  rw [gap]; exact div_le_div_of_nonneg_right h (by norm_num)

noncomputable abbrev X (n : ℕ) := Real.exp (N n/8)
noncomputable abbrev k (n : ℕ) := ⌊(n:ℝ)^(1/4:ℝ)⌋₊
noncomputable abbrev δ (n : ℕ) := (1/4:ℝ)^(k n)/2
noncomputable abbrev proposed (n : ℕ) := (N n+Real.sqrt (Real.log (1/δ n)))/Real.sqrt n

theorem calibration {n : ℕ} (h : Horizon n) :
    0<δ n ∧ (∃ hk : k n≤n,(P n).real (event n (k n) hk)=2*δ n) ∧
    2*δ n ≤ (P n).real {z | (1/16:ℝ)*(n:ℝ)^(-(1/4:ℝ))≤gain (out z)} ∧
    proposed n ≤ 3*(n:ℝ)^(-(3/8:ℝ)) := by
  have hn : 0<(n:ℝ) := by linarith [h.large]
  have hx : 0<X n := Real.exp_pos _
  have hx2 : 2≤X n := (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith [h.log_large,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hp (j : ℕ) : X n^j=Real.exp (j*(N n/8)) := by rw [X,← Real.exp_nat_mul]
  have hp2 : (n:ℝ)^(1/4:ℝ)=X n^2 := by rw [Real.rpow_def_of_pos hn,hp]; congr 1; unfold N; push_cast; ring
  have hp4 : Real.sqrt n=X n^4 := by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn,hp]; congr 1; unfold N; push_cast; ring
  have hp8 : (n:ℝ)=X n^8 := by rw [hp,show (8:ℕ)*(N n/8)=N n by push_cast; ring,Real.exp_log hn]
  have hneg2 : (n:ℝ)^(-(1/4:ℝ))=1/(X n)^2 := by rw [Real.rpow_neg hn.le,hp2,one_div]
  have hneg3 : (n:ℝ)^(-(3/8:ℝ))=1/(X n)^3 := by
    rw [Real.rpow_neg hn.le,one_div,Real.rpow_def_of_pos hn,hp]; congr 2; unfold N; push_cast; ring
  have hkl : (k n:ℝ)≤X n^2 := by rw [k,hp2]; exact Nat.floor_le (sq_nonneg _)
  have hku : X n^2<(k n:ℝ)+1 := by rw [k,hp2]; exact Nat.lt_floor_add_one _
  have hj : X n^2/2≤(k n:ℝ) := by nlinarith only [hku,hx2,sq_nonneg (X n-2)]
  have hkn : k n≤n := by
    apply Nat.cast_le (α:=ℝ).mp
    rw [hp8]; exact hkl.trans (pow_le_pow_right₀ (by linarith : 1≤X n) (by norm_num))
  have hd : 0<δ n := by unfold δ; positivity
  refine ⟨hd,⟨hkn,by rw [event_mass,δ]; ring⟩,?_,?_⟩
  · have h := terminal_run n (k n) hkn
    have hl : 1/(X n^2*4)≤min 1 ((k n:ℝ)/(2*Real.sqrt n)) := by
      rw [hp4]; apply le_min
      · rw [div_le_one (by positivity)]; nlinarith only [hx2,sq_nonneg (X n-2)]
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg (X n))]
    change 2*((1/4:ℝ)^(k n)/2)≤_
    rw [show 2*((1/4:ℝ)^(k n)/2)=(1/4:ℝ)^(k n) by ring]
    apply h.trans (measureReal_mono ?_)
    intro z hz; change _ ≤ gain (out z)
    rw [hneg2]; apply le_trans _ hz
    linarith only [hl,show (1/16:ℝ)*(1/X n^2)=1/(X n^2*4)/4 by ring]
  · have hlog : Real.log (1/δ n) = Real.log 2+k n*Real.log 4 := by
      rw [one_div,Real.log_inv,δ,Real.log_div (by positivity) (by norm_num),Real.log_pow,one_div,Real.log_inv]; ring
    have hN : N n≤X n := (Real.log_le_iff_le_exp (by linarith [h.log_large] : 0<N n)).mp (by change H n≤N n/8; linarith [h.first,h.log_large])
    have he : Real.sqrt (Real.log (1/δ n))≤2*X n := by
      apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩
      rw [hlog]; nlinarith only [hkl,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg (α:=ℝ) (k n)),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hx2,sq_nonneg (X n-2)]
    rw [proposed,hneg3,hp4,div_le_iff₀ (by positivity)]
    have hid : 3*(1/X n^3)*X n^4=3*X n := by field_simp
    linarith only [hN,he,hid]

theorem rules_out (C : ℝ) (hC : 0≤C) : ∀ᶠ n : ℕ in atTop,
    δ n < (P n).real {z | C*proposed n < gain (out z)} := by
  have hN : Tendsto N atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX : Tendsto X atTop atTop := Real.tendsto_exp_atTop.comp (hN.atTop_div_const (by norm_num : (0:ℝ)<8))
  filter_upwards [eventually_horizon,hX.eventually_gt_atTop (48*C)] with n h hn'
  have hn : 0<(n:ℝ) := by linarith [h.large]
  obtain ⟨hd,_,hl,hu⟩ := calibration h
  have hx : (n:ℝ)^(-(3/8:ℝ))*X n=(n:ℝ)^(-(1/4:ℝ)) := by
    have hx' : X n=(n:ℝ)^(1/8:ℝ) := by rw [X,Real.rpow_def_of_pos hn]; congr 1; unfold N; ring
    rw [hx',← Real.rpow_add hn]; norm_num
  have hsep := mul_lt_mul_of_pos_left hn' (Real.rpow_pos_of_pos hn (-(3/8:ℝ)))
  rw [hx] at hsep
  apply (show δ n < 2*δ n by linarith only [hd]).trans_le (hl.trans (measureReal_mono ?_))
  intro z hz
  change C*proposed n < gain (out z)
  change (1/16:ℝ)*(n:ℝ)^(-(1/4:ℝ)) ≤ gain (out z) at hz
  apply lt_of_lt_of_le _ hz
  nlinarith only [mul_le_mul_of_nonneg_left hu hC,hsep]
end LastIterate.Schedules.TerminalRun
