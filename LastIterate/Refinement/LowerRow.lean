module
public import LastIterate.Refinement.UpperRow
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
variable {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ}

theorem ramp_mono (N : ℕ) : Monotone (runningWeight N) := by
  intro i j h; unfold runningWeight; gcongr

theorem weighted_square_telescope (c B : ℕ → ℝ) {L : ℝ} (hc : Monotone c) (hc0 : 0≤c 0)
    (k : ℕ) (hB : ∀ j≤k,B j≤L) :
    (∑ j∈range k,c j*(B j-B (j+1)))≤c k*(L-B k) := by
  induction k with
  | zero => simpa using mul_nonneg hc0 (sub_nonneg.mpr (hB 0 le_rfl))
  | succ k ih =>
    have h := ih (fun j hj ↦ hB j (by omega))
    have hh := mul_le_mul_of_nonneg_right (hc (Nat.le_succ k)) (sub_nonneg.mpr (hB (k+1) le_rfl))
    rw [sum_range_succ]; linarith only [h,hh]

theorem ramp_origin_motion (U : ℕ → Euc d) {D : ℝ} {N : ℕ}
    (hm : ∀ j<N,‖U j-U (j+1)‖≤1) (hD : ∀ j≤N,‖U j-U 0‖≤D) :
    (∑ j∈range N,runningWeight N j*⟪U j-U (j+1),U j-U 0⟫) ≤ (D^2+N)/2 := by
  let B j := ‖U j-U 0‖^2
  let c := runningWeight N
  have hc j : 0≤c j := by dsimp [c,runningWeight]; positivity
  have he := weighted_square_telescope c B (ramp_mono N) (hc 0) N
    (fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _) (hD j hj) 2)
  have hc1 : c N≤1 := min_le_left ..
  have hdrop : c N*(D^2-B N)≤D^2 := by
    calc
      _ ≤ c N*D^2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (hc _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)).trans_eq (one_mul _)
  have hpoint j (hj : j<N) : 2*(c j*⟪U j-U (j+1),U j-U 0⟫) ≤ c j*(B j-B (j+1))+1 := by
    have hv := motion_inner (U j) (U (j+1)) (U 0)
    have hn := pow_le_pow_left₀ (norm_nonneg _) (hm j hj) 2
    have hl := mul_le_mul_of_nonneg_left hn (hc j)
    have h1 : c j≤1 := min_le_left ..
    have hmul := congrArg (c j*·) hv
    dsimp [B]; linarith only [hl,hmul,h1]
  have hsum := sum_le_sum (s:=range N) (fun j hj ↦ hpoint j (mem_range.mp hj))
  simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at hsum
  change (∑ j∈range N,c j*⟪U j-U (j+1),U j-U 0⟫)≤_
  linarith only [hsum,he,hdrop]

theorem lag_floor (o : ProxObjective H F) {N : ℕ} (hp : 0<N) (U : ℕ → Euc d) {D : ℝ}
    (hD : ∀ j≤N,‖U j-U 0‖≤D) {j : ℕ} (hj : j≤N) (hm : U j∈H) :
    moreau o ((N:ℝ)/8) (by positivity) (U N)-16*D^2/N≤F (U j) := by
  have ht := moreau_test o (by positivity : (0:ℝ)<N/8) (U N) hm
  have hnorm : ‖U N-U j‖≤2*D := by
    have h := norm_sub_le_norm_sub_add_norm_sub (U N) (U 0) (U j)
    rw [norm_sub_rev (U 0) (U j)] at h; linarith only [h,hD N le_rfl,hD j hj]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiv : ‖U N-U j‖^2/(2*((N:ℝ)/8)) ≤ 16*D^2/N := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hp)]
    nlinarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg N : (0:ℝ)≤N)]
  linarith only [ht,hdiv]

theorem ramp_origin (U b : ℕ → Euc d) {D : ℝ} {N : ℕ} {Y : Euc d}
    (hsum : (∑ j∈range N,runningWeight N j • b j)=sqrt N • Y)
    (hm : ∀ j<N,‖U j-U (j+1)‖≤1) (hD : ∀ j≤N,‖U j-U 0‖≤D) :
    (∑ j∈range N,runningWeight N j*⟪b j,U j-U N⟫) ≤
      sqrt N*‖Y‖*D + |∑ j∈range N,runningWeight N j*⟪b j-(U j-U (j+1)),U j-U 0⟫|+(D^2+N)/2 := by
  let c := runningWeight N
  let r j := U j-U (j+1)
  have h1 j : ⟪b j,U j-U N⟫=⟪b j,U 0-U N⟫+⟪b j-r j,U j-U 0⟫+⟪r j,U j-U 0⟫ := by
    rw [show U j-U N=(U 0-U N)+(U j-U 0) by abel,inner_add_right,inner_sub_left]; ring
  have h2 : (∑ j∈range N,c j*⟪b j,U 0-U N⟫) = sqrt N*⟪Y,U 0-U N⟫ := by
    simpa [c,sum_inner,real_inner_smul_left] using congrArg (fun p ↦ ⟪p,U 0-U N⟫) hsum
  have hd : ‖U 0-U N‖≤D := by rw [norm_sub_rev]; exact hD N le_rfl
  have h3 := mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg Y))) (sqrt_nonneg (N:ℝ))
  have h4 := ramp_origin_motion U hm hD
  change (∑ j∈range N,c j*⟪b j,U j-U N⟫) ≤ _
  simp_rw [h1,mul_add,sum_add_distrib]; rw [h2]
  change _ ≤ sqrt N*‖Y‖*D + |∑ j∈range N,c j*⟪b j-r j,U j-U 0⟫|+ _
  dsimp only [c,r]
  linarith only [h3,h4,le_abs_self (∑ j∈range N,runningWeight N j*⟪b j-(U j-U (j+1)),U j-U 0⟫)]

theorem lower_row (o : ProxObjective H F) (U b : ℕ → Euc d) {N : ℕ} (hp : 0<N) {D : ℝ} {Y : Euc d}
    (hsum : (∑ j∈range N,runningWeight N j • b j)=sqrt N • Y)
    (hmem : ∀ j<N,U j∈H) (hm : ∀ j<N,‖U j-U (j+1)‖≤1) (hD : ∀ j≤N,‖U j-U 0‖≤D)
    (hs : ∀ j<N,∀ q∈H,F (U j)+⟪b j,q-U j⟫-1/2≤F q) {z : Euc d} (hz : z∈H) :
    let h := moreau o ((N:ℝ)/8) (by positivity) (U N)
    let ω := rowWeight N
    let err := 16*D^2/N + 1/2 +
      (sqrt N*‖Y‖*D + |∑ j∈range N,runningWeight N j*⟪b j-(U j-U (j+1)),U j-U 0⟫|+(D^2+N)/2)/ω
    h+⟪(sqrt N/ω) • Y,z-U N⟫-err ≤ F z := by
  intro h ω err
  have hω0 : 0<ω := lt_of_lt_of_le (by positivity : (0:ℝ)<N/2) (row_weight_bounds hp).1
  let c := runningWeight N
  have hpnt j (hj : j<N) : c j*((h-16*D^2/N-1/2)+⟪b j,z-U N⟫-⟪b j,U j-U N⟫) ≤ c j*F z := by
    apply mul_le_mul_of_nonneg_left _ (by dsimp [c,runningWeight]; positivity)
    have h1 := hs j hj z hz
    have h2 := lag_floor o hp U hD hj.le (hmem j hj)
    rw [show z-U j=(z-U N)-(U j-U N) by abel,inner_sub_right] at h1
    dsimp [h]; linarith only [h1,h2]
  have hh := sum_le_sum (s:=range N) (fun j hj ↦ hpnt j (mem_range.mp hj))
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul] at hh
  have hb := congrArg (fun p ↦ ⟪p,z-U N⟫) hsum
  simp only [sum_inner,real_inner_smul_left] at hb
  have hh' : ω*(h-16*D^2/N-1/2)+sqrt N*⟪Y,z-U N⟫-
      (∑ j∈range N,c j*⟪b j,U j-U N⟫) ≤ ω*F z := by
    dsimp only [ω,rowWeight,c] at hh ⊢; rw [← hb]; linarith only [hh]
  have hor := ramp_origin U b hsum hm hD
  rw [real_inner_smul_left]
  dsimp only [err]
  have hdiv (L S Q A B Z T : ℝ) (h1 : ω*(L-A-1/2)+S*Q-Z≤ω*B) (h2 : Z≤T) :
      L+(S/ω)*Q-(A+1/2+T/ω)≤B := by
    apply (mul_le_mul_iff_right₀ hω0).mp
    field_simp; linarith only [h1,h2]
  exact hdiv _ _ _ _ _ _ _ hh' hor
end LastIterate.Refinement
