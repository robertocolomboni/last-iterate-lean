module

public import LastIterate.Signs.DateSamples
public import LastIterate.Signs.ExceptionalDates

/-! # Deterministic sample-path estimates in the two midpoint cases -/
public section
namespace LastIterate.Signs

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

variable {Ω : Type*} {q r L : ℕ}
namespace SignDates
variable (d : SignDates L r) {X : ℕ → Ω → RowVector q} {μ : Measure (RowVector q)} [IsProbabilityMeasure μ]

private theorem abs_prefix_le (hL : 2 ≤ L) (v : RowVector q) (ω : Ω) {j : ℕ} (hj : j ≤ r) :
    |⟪v,prefixValue X (d.date j) ω⟫| ≤ ∑ i ∈ Finset.range j, |⟪v,d.blockValue X i ω⟫| := by
  rw [d.prefix_blocks_sum hL X hj ω,inner_sum]
  exact Finset.abs_sum_le_sum_abs ..

/-- At a nonexceptional date the entire earlier sum is negligible at the
scale of that date. u denotes the actual row ratios, as expressed by hu. -/
theorem prior_sum_at_regular (hL : 8 ≤ L) (hiμ : Integrable id μ) (hc : (∫ x, x ∂μ)=0)
    (v : RowVector q) (ω : Ω) (u : Fin r → ℝ)
    (hu : ∀ i, |⟪v,d.blockValue X i.val ω⟫| = u i * projectedMoment μ v (d.len i))
    {j : Fin r} (hreg : j ∉ exceptionalDates (L:ℝ) u) :
    |⟪v,prefixValue X (d.date j.val) ω⟫| ≤ 32 * projectedMoment μ v (d.date (j.val+1)) / L := by
  let a := projectedMoment μ v (d.date (j.val+1))
  have ha : 0 ≤ a := projectedMoment_nonneg .. 
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hterm (i : ℕ) (hi : i ∈ Finset.range j.val) :
      |⟪v,d.blockValue X i ω⟫| ≤ (16*a)*(1/(L:ℝ)^(j.val-i)) := by
    have hij := Finset.mem_range.mp hi
    let b : Fin r := ⟨i,hij.trans j.isLt⟩
    have hratio : u b ≤ (L:ℝ)^(j.val-i) := by
      by_contra! hbad
      exact hreg (mem_exceptionalDates.mpr ⟨b,hij,hbad⟩)
    have hm := (d.moment_len_comparable hL hiμ hc v b.isLt).2
    have hscale := d.moment_spacing (by omega) hiμ hc v hij.le j.isLt
    let z := (L:ℝ)^(j.val-i)
    have hz : 0 < z := pow_pos hl _
    rw [mul_one_div, le_div_iff₀ hz, hu b]
    calc
      _ ≤ (z*projectedMoment μ v (d.date (i+1)))*z :=
        mul_le_mul_of_nonneg_right (mul_le_mul hratio hm (projectedMoment_nonneg ..) hz.le) hz.le
      _ = projectedMoment μ v (d.date (i+1))*(L:ℝ)^(2*(j.val-i)) := by
        rw [two_mul, pow_add]
        dsimp [z]; ring
      _ ≤ _ := hscale
  calc
    _ ≤ _ := d.abs_prefix_le (by omega) v ω j.isLt.le
    _ ≤ ∑ i ∈ Finset.range j.val, 16*a*(1/(L:ℝ)^(j.val-i)) := Finset.sum_le_sum hterm
    _ = 16*a * ∑ i ∈ Finset.range j.val, 1/(L:ℝ)^(j.val-i) := (Finset.mul_sum ..).symm
    _ ≤ 16*a*(2/L) := mul_le_mul_of_nonneg_left (date_geometric_sum (by exact_mod_cast (show 2 ≤ L by omega)) _) (by positivity)
    _ = _ := by dsimp [a]; ring

/-- A passing late row dominates its prefix at a nonexceptional index. -/
theorem regular_passing_nonnegative (hL : 8 ≤ L) (hiμ : Integrable id μ) (hc : (∫ x, x ∂μ)=0)
    (v : RowVector q) (ω : Ω) (u : Fin r → ℝ)
    (hu : ∀ i, |⟪v,d.blockValue X i.val ω⟫| = u i * projectedMoment μ v (d.len i))
    {g : ℝ} (hg : 0 ≤ g) (hLg : 128 ≤ g*L) {j : Fin r}
    (hreg : j ∉ exceptionalDates (L:ℝ) u)
    (hpass : g*projectedMoment μ v (d.len j) ≤ ⟪v,d.blockValue X j.val ω⟫) :
    0 ≤ ⟪v,prefixValue X (d.date (j.val+1)) ω⟫ := by
  let a := projectedMoment μ v (d.date (j.val+1))
  have ha : 0 ≤ a := projectedMoment_nonneg ..
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hpri := d.prior_sum_at_regular hL hiμ hc v ω u hu hreg
  have hsmall : 32*a/L ≤ g*a/4 := by
    apply (div_le_iff₀ hl).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hLg ha]
  have hblo := mul_le_mul_of_nonneg_left (d.moment_len_comparable hL hiμ hc v j.isLt).1 hg
  change _ ≤ 32*a/L at hpri
  change g*(a/2) ≤ _ at hblo
  rw [d.prefix_add_block (by omega) X j.isLt ω,inner_add_right]
  linarith only [(abs_le.mp (hpri.trans hsmall)).1,hblo,hpass,mul_nonneg hg ha]

/-- At an early index far enough from a small midpoint block, even the
entire prefix has magnitude <=1 on the same product-potential event. -/
theorem early_small_prefix (hL : 8 ≤ L) (hiμ : Integrable id μ) (hc : (∫ x, x ∂μ)=0)
    (v : RowVector q) (ω : Ω) (u : Fin r → ℝ)
    (hu : ∀ i, |⟪v,d.blockValue X i.val ω⟫| = u i * projectedMoment μ v (d.len i))
    {C : ℝ} (hC : 0 ≤ C) (hlog : 2*(C+32) ≤ Real.log (L:ℝ))
    (hpot : (∑ i, Real.log (max 1 (u i))) ≤ C*r)
    {j h : Fin r} (hjh : j.val ≤ h.val) (hsep : r ≤ 4*(h.val-j.val))
    (hmid : projectedMoment μ v (d.len h) < 1) :
    |⟪v,prefixValue X (d.date (j.val+1)) ω⟫| ≤ 1 := by
  let a := projectedMoment μ v (d.date (j.val+1))
  have ha : 0 ≤ a := projectedMoment_nonneg ..
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hmax (i : Fin r) : u i ≤ Real.exp (C*r) := by
    have hi := Finset.single_le_sum (f := fun i ↦ Real.log (max 1 (u i)))
      (fun k _ ↦ Real.log_nonneg (le_max_left ..)) (Finset.mem_univ i)
    exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left ..))).mp (hi.trans hpot))
  have hterm (i : ℕ) (hi : i ∈ Finset.range (j.val+1)) :
      |⟪v,d.blockValue X i ω⟫| ≤ Real.exp (C*r)*a := by
    have hij : i ≤ j.val := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
    let b : Fin r := ⟨i,hij.trans_lt j.isLt⟩
    rw [hu b]
    exact mul_le_mul (hmax b) ((d.moment_len_comparable hL hiμ hc v b.isLt).2.trans
      (projectedMoment_mono hiμ hc v (d.date_mono (by omega) (Nat.succ_le_succ hij) j.isLt)))
      (projectedMoment_nonneg ..) (Real.exp_pos _).le
  have hspan := d.moment_spacing (by omega) hiμ hc v hjh h.isLt
  have hm := (d.moment_len_comparable hL hiμ hc v h.isLt).1
  have hpow : Real.exp ((C+32)*r) ≤ (L:ℝ)^(2*(h.val-j.val)) := by
    rw [← Real.exp_log (pow_pos hl _), Real.exp_le_exp,Real.log_pow]
    have hsep' : (r:ℝ) ≤ 4*((h.val-j.val:ℕ):ℝ) := by exact_mod_cast hsep
    push_cast
    have ht := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (h.val-j.val) : (0:ℝ) ≤ (h.val-j.val:ℕ))
    have ht' := mul_le_mul_of_nonneg_left hsep' (by linarith : 0 ≤ C+32)
    linarith only [ht,ht']
  have hA : a*Real.exp ((C+32)*r) ≤ 32 := by
    have hh := mul_le_mul_of_nonneg_left hpow ha
    change a*_ ≤ _ at hspan
    linarith only [hh,hspan,hm,hmid]
  have hmass : (r:ℝ) * (Real.exp (C*r)*a) ≤ 1 := by
    have hs : 32*(r:ℝ) ≤ Real.exp (32*r) := by linarith only [Real.add_one_le_exp (32*(r:ℝ))]
    rw [add_mul,Real.exp_add] at hA
    have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg ha (Real.exp_pos (C*r)).le)
    linarith only [hh,hA]
  calc
    _ ≤ _ := d.abs_prefix_le (by omega) v ω j.isLt
    _ ≤ ∑ _i ∈ Finset.range (j.val+1), Real.exp (C*r)*a := Finset.sum_le_sum hterm
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt : ((j.val+1:ℕ):ℝ) ≤ r)
        (mul_nonneg (Real.exp_pos _).le ha)).trans hmass

end SignDates
end LastIterate.Signs
