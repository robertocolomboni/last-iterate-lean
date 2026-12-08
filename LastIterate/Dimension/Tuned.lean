module
public import LastIterate.Dimension.Fixed

/-! Both distinct tuning assertions for the centered ball. -/
public section
namespace LastIterate.Dimension
open Set Real
noncomputable section

theorem log_sqrt_est {x : ℝ} (hx : 0<x) : log x≤2*(sqrt x-1) := by
  have he := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at he; linarith

theorem height_shrink {n d : ℕ} (hn : 0<n) (hd : 0<d) :
    let h := height d n
    h/2≤height d (n/h) := by
  let h := height d n
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have h1 : 1≤h := height_one hd (by exact_mod_cast hn)
  have hh : h≤1+log n := min_le_right ..
  have hpos := zero_lt_one.trans_le h1
  have hlog : log h≤h/2 := by
    nlinarith only [log_sqrt_est hpos,sq_sqrt hpos.le,sq_nonneg (sqrt h-2)]
  apply le_min
  · linarith only [show h≤d from min_le_left ..,h1]
  · rw [log_div hn'.ne' hpos.ne']; linarith only [hh,hlog]

theorem tuned_at_step {n d : ℕ} (hn : 0<n) (hd : 0<d) {η : ℝ} (hη : 0<η) :
    (1/60000:ℝ)*sqrt (height d n/n)≤unitWorst d n η := by
  let N : ℝ := n
  let h := height d n
  let q := sqrt (h/N)
  let R := unitWorst d n η
  have hn' : 0<N := by dsimp [N]; exact_mod_cast hn
  have h1 : 1≤h := height_one hd (by exact_mod_cast hn)
  have hh : h≤1+log N := min_le_right ..
  have hpos := zero_lt_one.trans_le h1
  have hhN : h≤N := by linarith only [hh,log_le_sub_one_of_pos hn']
  have hq : 0<q := sqrt_pos.mpr (div_pos hpos hn')
  have hq2 : q^2=h/N := sq_sqrt (div_pos hpos hn').le
  have hq1 : q≤1 := (sqrt_le_iff).mpr ⟨zero_le_one,by simpa using (div_le_one hn').mpr hhN⟩
  change 1/60000*q≤R
  -- Small steps: q ≤ 1/(n eta), equivalently eta ≤ 1/sqrt(n h).
  by_cases hs : q≤(N*η)⁻¹
  · have hv := (slow_floor hn hη).trans (slow_affine_ball hd hn hη)
    have hm := le_min hq1 hs
    linarith only [hv,hm,hq]
  -- Large steps, then the intermediate window.
  by_cases hl : q≤η
  · have hosc := absolute_ball hd hn hη
    have hv : q/2≤min 1 (η/2) := le_min (by linarith) (by linarith)
    linarith only [hv,hosc,hq]
  have hm : N/h≤cutoff n η := by
    apply le_trans _ (le_max_right 1 _)
    refine le_min ((div_le_iff₀ hpos).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h1 hn'.le])) ?_
    rw [inv_pow,le_inv_comm₀ (div_pos hn' hpos) (sq_pos_of_pos hη),inv_div]
    exact (sq_le_sq' (by linarith : -q≤η) (le_of_not_ge hl)).trans_eq hq2
  let H := height d (cutoff n η)
  have hH : h/2≤H := (height_shrink hn hd).trans (height_mono _ (div_pos hn' hpos) hm)
  let a := (N*η)⁻¹
  let b := η*h/2
  have ha : 0<a := inv_pos.mpr (mul_pos hn' hη)
  have hb : 0<b := by dsimp [b]; positivity
  have hprod : 2*(a*b)=q^2 := by rw [hq2]; dsimp [a,b]; field_simp
  have hag : q≤a+b := by nlinarith only [sq_nonneg (a-b),hprod,hq,ha,hb]
  have hsum : q≤a+η*H := by dsimp [b] at hag; linarith only [hag,mul_le_mul_of_nonneg_left hH hη.le]
  have hcap := le_min hq1 hsum
  have hfix := dim_fixed hn hd hη
  linarith only [hcap,hfix,hq]

theorem canonical_step {n d : ℕ} (hn : 0<n) (hd : 0<d) :
    (1/60000:ℝ)*height d n/sqrt n≤unitWorst d n (1/sqrt n) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr := sqrt_pos.mpr hn'
  have hcut : cutoff n (1/sqrt n)=n := by
    simp only [cutoff,one_div,inv_inv,sq_sqrt hn'.le,min_self,max_eq_right (show (1:ℝ)≤n by exact_mod_cast hn)]
  have hh := height_one hd (by exact_mod_cast hn : (1:ℝ)≤n)
  have hsize : height d n/sqrt n≤2 := by
    apply (div_le_iff₀ hr).mpr
    linarith only [show height d n≤1+log n from min_le_right ..,log_sqrt_est hn']
  have hfix := dim_fixed hn hd (one_div_pos.mpr hr)
  rw [hcut] at hfix
  have hcap : height d n/sqrt n/2≤min 1 (((n:ℝ)*(1/sqrt n))⁻¹+1/sqrt n*height d n) := by
    refine le_min (by linarith) ?_
    simp only [div_eq_mul_inv,one_mul]
    have hnon : 0≤((n:ℝ)*(sqrt n)⁻¹)⁻¹ := by positivity
    have hprod := mul_nonneg (zero_le_one.trans hh) (inv_pos.mpr hr).le
    linarith only [hnon,hprod]
  rw [show (1/60000:ℝ)*height d n/sqrt n=1/30000*(height d n/sqrt n/2) by ring]
  exact (mul_le_mul_of_nonneg_left hcap (by norm_num)).trans hfix

theorem dim_tuned {n d : ℕ} (hn : 0<n) (hd : 0<d) :
    (1/60000:ℝ)*sqrt (height d n/n)≤sInf (unitWorst d n '' Ioi 0) ∧
    (1/60000:ℝ)*height d n/sqrt n≤unitWorst d n (1/sqrt n) := by
  refine ⟨le_csInf ⟨_,⟨1,zero_lt_one,rfl⟩⟩ ?_,canonical_step hn hd⟩
  rintro _ ⟨η,hη,rfl⟩
  exact tuned_at_step hn hd hη

end
end LastIterate.Dimension
