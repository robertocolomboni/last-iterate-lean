module
public import LastIterate.Spectral.OneTune
/-! Exact scalar summation for decreasing smoothing parameters: the
harmonic interval differs from its logarithm by at most the reciprocal
of its lower endpoint, including ratios near one. -/
public section
namespace LastIterate.Spectral
open Real Finset
open scoped BigOperators
@[expose] noncomputable def harm (l h : ℕ) : ℝ := ∑ i∈range h,1/((l:ℝ)+i)
theorem log_step {a : ℝ} (ha : 1≤a) :
    1/(a+1)≤log (a+1)-log a ∧ log (a+1)-log a≤1/a := by
  have h := zero_lt_one.trans_le ha
  have hp : 0<(a+1)/a := by positivity
  have he : 1-((a+1)/a)⁻¹=1/(a+1) := by field_simp;ring
  have he' : (a+1)/a-1=1/a := by field_simp; ring
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hu := Real.log_le_sub_one_of_pos hp
  rw [log_div (by positivity) h.ne'] at hl hu
  exact ⟨he ▸ hl,he' ▸ hu⟩
theorem harm_bounds {l : ℕ} (hl : 0<l) (h : ℕ) :
    let T := log (((l:ℝ)+h)/l)
    T≤harm l h ∧ harm l h≤2*T ∧ harm l h≤T+1/(l:ℝ)-1/((l:ℝ)+h) := by
  intro T
  have hl' : 0<(l:ℝ) := Nat.cast_pos.mpr hl
  change log (((l:ℝ)+h)/l)≤_ ∧ _≤2*log (((l:ℝ)+h)/l) ∧ _≤log (((l:ℝ)+h)/l)+_-_
  induction h with
  | zero => simp [harm,hl'.ne']
  | succ h ih =>
    let a := (l:ℝ)+h
    have h₁ : (1:ℝ)≤l := by exact_mod_cast hl
    have ha : 1≤a := by dsimp [a]; linarith [Nat.cast_nonneg h (α:=ℝ)]
    have hp := zero_lt_one.trans_le ha
    have hstep := log_step ha
    have htwo : 1/a≤2*(1/(a+1)) := by rw [mul_one_div,div_le_div_iff₀ hp (by positivity)]; linarith only [ha]
    have he : harm l (h+1)=harm l h+1/a := by rw [harm,sum_range_succ]; rfl
    have hlog : log (((l:ℝ)+(h+1:ℕ))/l)=log (((l:ℝ)+h)/l)+(log (a+1)-log a) := by
      rw [log_div (by positivity) hl'.ne',log_div (by positivity) hl'.ne']
      push_cast; dsimp [a]; rw [←add_assoc]; ring
    rw [he,hlog]
    have hh : ((l:ℝ)+(h+1:ℕ))=a+1 := by dsimp [a];push_cast;ring
    rw [hh]; rcases ih with ⟨hA,hB,hC⟩
    exact ⟨by linarith only [hA,hstep.2],by linarith only [hB,htwo,hstep.1],by linarith only [hC,hstep.1]⟩
end LastIterate.Spectral
