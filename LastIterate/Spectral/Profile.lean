module
public import LastIterate.Refinement.Calibration
/-! Quantitative profile bounds, including small spans where an
additive constant cannot be absorbed uniformly. -/
public section
namespace LastIterate.Spectral
open Real Refinement
theorem profile_den {d t : ℝ} (hd : 0<d) (ht : 0≤t) : 1≤log (exp 1+t/d) := by
  exact (log_exp 1).symm.le.trans (log_le_log (exp_pos _) (le_add_of_nonneg_right (div_nonneg ht hd.le)))
theorem profile_pos_le {d t : ℝ} (hd : 0<d) (ht : 0≤t) : 0≤profile d t ∧ profile d t≤t :=
  ⟨div_nonneg ht (zero_le_one.trans (profile_den hd ht)),div_le_self ht (profile_den hd ht)⟩
theorem small_profile {d t B : ℝ} (hd : 0<d) (ht : 0≤t) (hB : t/d≤B) :
    t≤(exp 1+B)*profile d t := by
  have hd' := zero_lt_one.trans_le (profile_den hd ht)
  have h := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg (exp_pos 1) (div_nonneg ht hd.le))
  have eq : log (exp 1+t/d)*profile d t=t := mul_div_cancel₀ _ hd'.ne'
  exact eq.symm.le.trans (mul_le_mul_of_nonneg_right (by linarith only [h,hB]) (profile_pos_le hd ht).1)
theorem profile_mono {d u v : ℝ} (hd : 0<d) (hu : 0≤u) (huv : u≤v) : profile d u≤profile d v := by
  have hv := hu.trans huv
  let a := exp 1+u/d
  let b := exp 1+v/d
  have ha : 0<a := add_pos_of_pos_of_nonneg (exp_pos _) (div_nonneg hu hd.le)
  have hb : 0<b := add_pos_of_pos_of_nonneg (exp_pos _) (div_nonneg hv hd.le)
  have hl : log b-log a≤(v-u)/(d*a) := by
    rw [←log_div hb.ne' ha.ne']
    refine (log_le_sub_one_of_pos (div_pos hb ha)).trans_eq ?_
    dsimp [a,b] at *; field_simp; ring
  have hm : u≤d*a := by dsimp [a];rw [mul_add,mul_div_cancel₀ _ hd.ne'];linarith only [mul_nonneg hd.le (exp_pos 1).le]
  have h₁ : u*((v-u)/(d*a))≤v-u := by
    rw [←mul_div_assoc,div_le_iff₀ (mul_pos hd ha)]
    exact (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr huv)).trans_eq (mul_comm ..)
  have h₂ := (mul_le_mul_of_nonneg_left hl hu).trans h₁
  have h₃ := mul_le_mul_of_nonneg_left (profile_den hd hu) (sub_nonneg.mpr huv)
  change u/log a≤v/log b
  apply (div_le_div_iff₀ (zero_lt_one.trans_le (profile_den hd hu)) (zero_lt_one.trans_le (profile_den hd hv))).mpr
  change (v-u)*1≤(v-u)*log a at h₃
  linarith only [h₂,h₃]
theorem profile_double {d t : ℝ} (hd : 0<d) (ht : 0≤t) : profile d (2*t)≤2*profile d t := by
  unfold profile
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le (profile_den hd ht))
  apply log_le_log (add_pos_of_pos_of_nonneg (exp_pos _) (div_nonneg ht hd.le))
  gcongr;linarith only [ht]
end LastIterate.Spectral
