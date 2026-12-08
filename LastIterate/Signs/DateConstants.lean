module

public import LastIterate.Signs.MidpointCounts

/-! # Choice of numerical separation, count and tail constants -/
public section
namespace LastIterate.Signs

open scoped BigOperators

theorem exists_separation_root {p g C₀ : ℝ} (hp : 0 < p) (hg : 0 < g) :
    ∃ L : ℕ, 8 ≤ L ∧ 128 ≤ g*L ∧ C₀ ≤ (p/16)*Real.log L ∧ 2*(C₀+32) ≤ Real.log L := by
  let S := max (16*C₀/p) (2*(C₀+32))
  obtain ⟨L,hL⟩ := exists_nat_ge (max (8:ℝ) (max (128/g) (Real.exp S)))
  have h8 : (8:ℝ) ≤ L := (le_max_left ..).trans hL
  have h1 : 128/g ≤ L := (le_max_left ..).trans ((le_max_right ..).trans hL)
  have h2 : Real.exp S ≤ L := (le_max_right ..).trans ((le_max_right ..).trans hL)
  have hS : S ≤ Real.log L := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos S) h2
  have hs1 := ((div_le_iff₀ hp).mp ((le_max_left ..).trans hS : 16*C₀/p ≤ Real.log L))
  exact ⟨L, by exact_mod_cast h8, by linarith only [(div_le_iff₀ hg).mp h1],
    by linarith only [hs1], (le_max_right ..).trans hS⟩

/-- Once r>=C(q+1), the entire product failure probability plus the late
row failure probability are <=exp(-cr). -/
theorem exists_date_sample_scale {cR CR : ℝ} (hcR : 0 < cR) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {q r : ℕ}, C*((q:ℝ)+1) ≤ r →
      8 ≤ r ∧ q ≤ r ∧ CR*((q:ℝ)+1) ≤ (r-middleIndex r:ℕ) ∧
        Real.exp (-(r:ℝ))+Real.exp (-cR*(r-middleIndex r:ℕ)) ≤ Real.exp (-c*r) := by
  let c := min 1 (cR/2) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let C := max 8 (max (2*CR) (Real.log 2/c))
  have h8 : 8 ≤ C := le_max_left ..
  have hrow : 2*CR ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hlog : Real.log 2/c ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hc1 : 2*c ≤ 1 := by dsimp [c]; linarith only [min_le_left (1:ℝ) (cR/2)]
  have hc2 : 4*c ≤ cR := by dsimp [c]; linarith only [min_le_right (1:ℝ) (cR/2)]
  refine ⟨c,C,hc,by linarith only [h8],?_⟩
  intro q r hr
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hh := mul_nonneg (by linarith only [h8] : 0 ≤ C) hq
  have hCr : C ≤ r := by nlinarith only [hr,hh]
  have h8r : (8:ℝ) ≤ r := h8.trans hCr
  have hhalf : r ≤ 2*(r-middleIndex r) := by unfold middleIndex; omega
  have hhalf' : (r:ℝ) ≤ 2*((r-middleIndex r:ℕ):ℝ) := by exact_mod_cast hhalf
  have hqr : (q:ℝ) ≤ r := by nlinarith only [hr,h8,mul_le_mul_of_nonneg_right h8 hq,hq]
  have hmass := mul_le_mul_of_nonneg_right hrow (by positivity : (0:ℝ) ≤ q+1)
  refine ⟨by exact_mod_cast h8r,by exact_mod_cast hqr,by linarith only [hr,hmass,hhalf'],?_⟩
  have hcin : Real.log 2 ≤ c*r := by linarith only [(div_le_iff₀ hc).mp (hlog.trans hCr)]
  have h2 : 2 ≤ Real.exp (c*r) := (Real.log_le_iff_le_exp (by norm_num)).mp hcin
  have he1 : -(r:ℝ) ≤ -(2*c*r) := by linarith only [mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg r)]
  have he2 : -cR*((r-middleIndex r:ℕ):ℝ) ≤ -(2*c*r) := by
    linarith only [mul_le_mul_of_nonneg_left hhalf' hc.le,
      mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg (r-middleIndex r))]
  calc
    _ ≤ Real.exp (-(2*c*r))+Real.exp (-(2*c*r)) := add_le_add (Real.exp_le_exp.mpr he1) (Real.exp_le_exp.mpr he2)
    _ ≤ Real.exp (c*r)*Real.exp (-(2*c*r)) := by
      linarith only [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(2*c*r))).le]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end LastIterate.Signs
