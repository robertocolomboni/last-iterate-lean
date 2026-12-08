module

public import LastIterate.Levels.Witness

/-! Dyadic visit groups and the 256-fold outer scales. -/

public section
namespace LastIterate
open Real

@[expose] def visitGroups (n : ℕ) : Finset ℕ :=
  insert n ((Finset.range (n+1)).filter (fun j ↦ ∃ t≤n, j=2^t))

theorem exists_visit_group {n N : ℕ} (hN : 0<N) (hn : N≤n) :
    ∃ j ∈ visitGroups n, N≤j ∧ j<2*N ∧ j≤n := by
  let t := Nat.clog 2 N
  let j := min n (2^t)
  have hpow : N≤2^t := Nat.le_pow_clog (by decide) N
  have hd : 2^t < 2*N := by
    by_cases ht : t=0
    · rw [ht,pow_zero];omega
    have hN' : 1<N := by
      by_contra! h
      have he : N=1 := by omega
      simp [t,he] at ht
    have h₁ : 2^(t-1)<N := Nat.pow_pred_clog_lt_self 2 hN'
    have he : 2^t=2^(t-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1≤t)]
    rw [he]
    omega
  have hmn : j≤n := min_le_left ..
  refine ⟨j,?_,le_min hn hpow,(min_le_right ..).trans_lt hd,hmn⟩
  by_cases h : n≤2^t
  · simp [visitGroups,j,min_eq_left h]
  have ht : t≤n := (Nat.le_of_lt (Nat.lt_two_pow_self ..)).trans (le_of_not_ge h)
  simp only [visitGroups,Finset.mem_insert,Finset.mem_filter,Finset.mem_range]
  right
  exact ⟨by omega,t,ht,min_eq_right (le_of_not_ge h)⟩

@[expose] def steepLag (j t : ℕ) : ℕ := 256^t*j

theorem steepLag_succ (j t : ℕ) : steepLag j (t+1)=256*steepLag j t := by
  simp [steepLag,pow_succ];ring

theorem exists_steep_last {j n : ℕ} (hj : 0<j) (hjn : j≤n) :
    ∃ m : ℕ, steepLag j m≤n ∧ n<steepLag j (m+1) := by
  have hbig : ∃ t, n<steepLag j t := by
    refine ⟨n,?_⟩
    have hh : n<2^n := Nat.lt_two_pow_self
    have hp : 2^n≤256^n := Nat.pow_le_pow_left (by decide) n
    exact hh.trans_le (hp.trans (Nat.le_mul_of_pos_right _ hj))
  let t := Nat.find hbig
  have ht : n<steepLag j t := Nat.find_spec hbig
  have ht₀ : 0<t := by
    by_contra! h
    rw [show t=0 by omega] at ht
    simpa [steepLag] using lt_of_le_of_lt hjn ht
  refine ⟨t-1,le_of_not_gt (Nat.find_min hbig (show t-1<t by omega)),?_⟩
  rwa [Nat.sub_add_cancel ht₀]

theorem steepLag_mono (j : ℕ) : Monotone (steepLag j) :=
  monotone_nat_of_le_succ (fun t ↦ by rw [steepLag_succ];omega)

theorem sqrt_steepLag_succ (j t : ℕ) : sqrt (steepLag j (t+1))=16*sqrt (steepLag j t) := by
  rw [steepLag_succ,Nat.cast_mul,Nat.cast_ofNat,sqrt_mul (by norm_num),show (256:ℝ)=16^2 by norm_num,
    sqrt_sq (by norm_num)]

theorem sqrt_steepLag (j t : ℕ) : sqrt (steepLag j t)=(16:ℝ)^t*sqrt j := by
  induction t with
  | zero => simp [steepLag]
  | succ t ih => rw [sqrt_steepLag_succ,ih,pow_succ];ring

end LastIterate
