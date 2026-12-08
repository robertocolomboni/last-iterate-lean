module

public import LastIterate.Forecast.Interval

/-! The literal integer lag partition from the variation proof. -/

public section
namespace LastIterate
open Real

/-- Fix a terminal target j. Above it, jump straight to j below 512;
otherwise retain at least the ceiling of K/256, exactly as in the source. -/
@[expose] def variationNext (j K : ℕ) : ℕ :=
  if K ≤ j then K else if K < 512 then j else max j ((K+255)/256)

theorem variationNext_spec {j K : ℕ} (hj : 0 < j) (hlt : j < K) :
    j ≤ variationNext j K ∧ variationNext j K < K ∧ K ≤ 512 * variationNext j K ∧
    (j < variationNext j K → 128*variationNext j K ≤ K ∧ K ≤ 256*variationNext j K) := by
  simp only [variationNext,ite_eq_right (not_le_of_gt hlt)]
  split <;> omega

@[expose] def variationLag (j N : ℕ) : ℕ → ℕ
  | 0 => N
  | i+1 => variationNext j (variationLag j N i)

theorem exists_variation_partition {j N : ℕ} (hj : 0 < j) (hjN : j ≤ N) :
    ∃ L : ℕ, variationLag j N L = j ∧
      (∀ i < L, j ≤ variationLag j N (i+1) ∧ variationLag j N (i+1) < variationLag j N i ∧
        variationLag j N i ≤ 512*variationLag j N (i+1) ∧
        (i+1<L → 128*variationLag j N (i+1) ≤ variationLag j N i ∧
          variationLag j N i ≤ 256*variationLag j N (i+1))) ∧
      (L:ℝ) ≤ 1 + log ((N:ℝ)/j) / log 128 := by
  let K := variationLag j N
  have h₀ : K 0 = N := rfl
  have hstep (i) : K (i+1) = variationNext j (K i) := rfl
  have hlower (i) : j ≤ K i := by
    induction i with
    | zero => exact hjN
    | succ i ih =>
      rw [hstep]
      obtain h | h := ih.eq_or_lt
      · simp [variationNext,←h]
      · exact (variationNext_spec hj h).1
  have hstop (i : ℕ) : K i - j ≤ N-j-i := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      rw [hstep]
      obtain he | he := (hlower i).eq_or_lt
      · simp [variationNext,←he]
      · have hh := (variationNext_spec hj he).2.1
        omega
  have hex : ∃ i, K i = j := ⟨N,by have := hstop N;have := hlower N;omega⟩
  let L := Nat.find hex
  have hL : K L = j := Nat.find_spec hex
  have hbefore (i) (hi : i<L) : j < K i := lt_of_le_of_ne (hlower i)
    (Ne.symm (Nat.find_min hex hi))
  have hs (i) (hi : i<L) :
      j ≤ K (i+1) ∧ K (i+1)<K i ∧ K i ≤ 512*K (i+1) ∧
      (i+1<L → 128*K (i+1) ≤ K i ∧ K i ≤ 256*K (i+1)) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := variationNext_spec hj (hbefore i hi)
    exact ⟨h₁,h₂,h₃,fun h ↦ h₄ (hbefore (i+1) h)⟩
  refine ⟨L,hL,hs,?_⟩
  have hg (i : ℕ) (hi : i ≤ L-1) : 128^i*K i ≤ N := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      have h := ((hs i (by omega)).2.2.2 (by omega)).1
      calc 128^(i+1)*K (i+1) = 128^i*(128*K (i+1)) := by ring
           _ ≤ 128^i*K i := Nat.mul_le_mul_left _ h
           _ ≤ N := ih (by omega)
  have hb := (Nat.mul_le_mul_left (128^(L-1)) (hlower (L-1))).trans (hg (L-1) le_rfl)
  have hpow : (128:ℝ)^(L-1) ≤ (N:ℝ)/j :=
    (le_div_iff₀ (Nat.cast_pos.mpr hj)).mpr (by exact_mod_cast hb)
  have hl := log_le_log (show (0:ℝ)<128^(L-1) by positivity) hpow
  rw [log_pow] at hl
  have hlog : (0:ℝ)<log 128 := log_pos (by norm_num)
  have hratio := (le_div_iff₀ hlog).mpr hl
  have hLbound : (L:ℝ) ≤ 1 + (L-1:ℕ) := by exact_mod_cast (show L ≤ 1+(L-1) by omega)
  linarith

end LastIterate
