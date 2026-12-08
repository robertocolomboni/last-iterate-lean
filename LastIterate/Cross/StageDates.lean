module

public import LastIterate.Cross.Dates

/-! The deterministic date partition, including positive row indices,
opening/anchor/closing ordering, and all local window bounds. -/

public section
namespace LastIterate.Cross
open Real

@[expose] noncomputable def stageJ (n : ℕ) (L : ℝ) (s : ℕ) : ℕ := largeLag (n-s) L
@[expose] noncomputable def stageT (n Q r : ℕ) (L : ℝ) (s : ℕ) : ℕ := smallLag (stageJ n L s) Q r
@[expose] noncomputable def stageAnchor (n : ℕ) (L : ℝ) (s : ℕ) : ℕ := n-stageJ n L s
@[expose] noncomputable def stageClose (n Q r : ℕ) (L : ℝ) (s : ℕ) : ℕ := n-stageT n Q r L s

theorem stage_dates {n Q r s : ℕ} {L : ℝ} (hQ : 0<Q) (hL : 1≤L) (hk : cutoff n Q r L<n)
    (hs : s≤n-cutoff n Q r L) :
    let J := stageJ n L s
    let t := stageT n Q r L s
    0<t ∧ t≤J ∧ 2*J≤n-s ∧ s≤stageAnchor n L s ∧
      stageAnchor n L s≤stageClose n Q r L s ∧ stageClose n Q r L s≤n ∧
      t≤n ∧ (∀ b : Fin r,2*(t*Q^b.val)≤J) ∧ (J:ℝ)≤span Q r*t ∧
      log ((n-s:ℕ)/ (t:ℝ))≤log 2+log (span Q r)+6*log (1+L) := by
  intro J t
  obtain ⟨ht,hmatch,hhalf,hspan,hlog⟩ := date_room hQ hL hk (show cutoff n Q r L≤n-s by omega)
  change 0<t at ht
  change 2*t*Q^(r-1)≤J at hmatch
  change 2*J≤n-s at hhalf
  have hpow : 1≤Q^(r-1) := pow_pos hQ _
  have hj := Nat.le_mul_of_pos_right (2*t) hpow
  have hsmall : t≤J := by omega
  refine ⟨ht,hsmall,hhalf,?_,?_,Nat.sub_le ..,by omega,?_,hspan,hlog⟩
  · change s≤n-J
    omega
  · exact Nat.sub_le_sub_left hsmall n
  · intro b
    have he := Nat.pow_le_pow_right hQ (show b.val≤r-1 by omega)
    simpa only [mul_assoc] using (Nat.mul_le_mul_left (2*t) he).trans hmatch

end LastIterate.Cross

