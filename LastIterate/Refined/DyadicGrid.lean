module
public import LastIterate.Refined.Dates

/-! Every integer between two power-of-two endpoints is in a left half
of some endpoint block. Its union cost is logarithmic in their ratio, not
linear in the number of calendar dates. -/
@[expose] public section
namespace LastIterate.Refined
open Real

theorem dyadic_grid {a b : ℕ} (hab : a≤b) :
    (∀ j : ℕ,2^a≤j → j≤2^b → ∃ i∈Finset.Icc a b,j≤2^i ∧ 2^i≤2*j) ∧
    ((Finset.Icc a b).card:ℝ)=1+log ((2:ℝ)^b/2^a)/log 2 := by
  constructor
  · intro j hj hbj
    have hp : 0<j := (pow_pos (by decide : 0<2) a).trans_le hj
    have ha := (Nat.le_log2 hp.ne').mpr hj
    have hb := (Nat.le_log2 hp.ne').mp (le_refl j.log2)
    by_cases eq : j=2^j.log2
    · have hlog : j.log2≤b := by
        have h := hbj
        conv_lhs at h => rw [eq]
        exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
      exact ⟨j.log2,Finset.mem_Icc.mpr ⟨ha,hlog⟩,eq.le,by omega⟩
    · have hlog : j.log2<b := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        exact (lt_of_le_of_ne hb (Ne.symm eq)).trans_le hbj
      refine ⟨j.log2+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        ((Nat.log2_lt hp.ne').mp (Nat.lt_succ_self j.log2)).le,?_⟩
      rw [pow_succ];omega
  · rw [Nat.card_Icc,Nat.cast_sub (show a≤b+1 by omega),Nat.cast_add,Nat.cast_one,
      log_div (by positivity) (by positivity),log_pow,log_pow]
    have hp : log 2≠0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
    field_simp [hp]
    ring

end LastIterate.Refined
