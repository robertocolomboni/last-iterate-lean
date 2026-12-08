module
public import LastIterate.Dimension.Full
/-! The introduction takes the best constant step in the *unbounded* stationary-selector
example; the centered-ball tuning theorem alone does not give this statement in physical units. -/
public section
namespace LastIterate.Illustrations
open Set Real Dimension
theorem physical_rate_le_formula {d n : ℕ} (hd : 0<d) (hn : 0<n) {D G η : ℝ}
    (hD : 0<D) (hG : 0<G) (hη : 0<η) :
    (1/1600:ℝ)*(D*G*sqrt (height d n/n))≤(1/1600:ℝ)*(min (D*G) (D^2/(n*η))+η*G^2*height d n) := by
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hh := height_one hd (Nat.one_le_cast.mpr hn)
  have hp : 0≤height d n := zero_le_one.trans hh
  have hle : height d n≤n := by
    linarith only [show height d n≤1+log n from min_le_right ..,log_le_sub_one_of_pos hn']
  have hs : sqrt (height d n/n)≤1 := (sqrt_le_iff).mpr ⟨zero_le_one,by simpa using (div_le_one hn').mpr hle⟩
  let q := D*G*sqrt (height d n/n)
  let a := D^2/(n*η)
  let b := η*G^2*height d n
  have hq : 0≤q := by dsimp [q];positivity
  have ha : 0≤a := by dsimp [a];positivity
  have hb : 0≤b := by dsimp [b];positivity
  have hqDG : q≤D*G := mul_le_of_le_one_right (mul_pos hD hG).le hs
  have he : q^2=a*b := by
    dsimp [q,a,b]
    rw [mul_pow,sq_sqrt (div_nonneg hp hn'.le)]
    field_simp
  have hsum : q≤a+b := by
    by_contra! hlt
    have h : (a+b)^2<q^2 := by nlinarith only [mul_pos (sub_pos.mpr hlt) (add_pos_of_nonneg_of_pos (add_nonneg ha hb) ((add_nonneg ha hb).trans_lt hlt))]
    nlinarith only [h,he,sq_nonneg (a-b),mul_nonneg ha hb]
  have h : q≤min (D*G) a+b := by rw [←min_add_add_right];exact le_min (by linarith only [hqDG,hb]) hsum
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem physical_tuned_witness {d n : ℕ} (hd : 0<d) (hn : 0<n) {D G η : ℝ}
    (hD : 0<D) (hG : 0<G) (hη : 0<η) :
    ∃ X : Example d n D G η univ,(1/1600:ℝ)*(D*G*sqrt (height d n/n))≤X.gap := by
  obtain ⟨X,hX⟩ := full_witness hd hn hD hG hη
  exact ⟨X,(physical_rate_le_formula hd hn hD hG hη).trans hX⟩

theorem physical_best_step {d n : ℕ} (hd : 0<d) (hn : 0<n) {D G : ℝ} (hD : 0<D) (hG : 0<G) :
    (1/1600:ℝ)*(D*G*sqrt (height d n/n))≤sInf (selectedWorst d hn D G '' Ioi 0) := by
  refine le_csInf ⟨_,⟨1,zero_lt_one,rfl⟩⟩ ?_
  rintro _ ⟨η,hη,rfl⟩
  exact (physical_rate_le_formula hd hn hD hG hη).trans (dim_full hn hd hD hG hη)

end LastIterate.Illustrations
