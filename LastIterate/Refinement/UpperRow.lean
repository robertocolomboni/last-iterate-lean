module
public import LastIterate.Refinement.RowKinematics
public import LastIterate.Refinement.Moreau
public import LastIterate.Averages
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
variable {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ}

theorem penalty_split {u b : ℝ} (hb : 0<b) (hbu : b<u) (A B : ℝ) :
    (A+B)^2/(2*u) ≤ A^2/(2*(u-b))+B^2/(2*b) := by
  have h₀ : 0<u := hb.trans hbu
  have h₁ : 0<u-b := sub_pos.mpr hbu
  field_simp
  nlinarith only [sq_nonneg (b*A-(u-b)*B)]

theorem moreau_spatial_split (o : ProxObjective H F) {u b : ℝ} (hb : 0<b) (hbu : b<u) (a x : Euc d) :
    moreau o u (hb.trans hbu) a ≤ moreau o b hb x+‖a-x‖^2/(2*(u-b)) := by
  let p := o.prox b hb x
  have ht := moreau_test o (hb.trans hbu) a (o.prox_spec hb x).1
  have htr := norm_sub_le_norm_sub_add_norm_sub a x p
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
  have hs := penalty_split hb hbu ‖a-x‖ ‖x-p‖
  apply ht.trans
  rw [moreau,o.proxDisplacement_eq hb]
  change F p+‖a-p‖^2/(2*u)≤F p+‖x-p‖^2/(2*b)+_
  linarith only [div_le_div_of_nonneg_right hsq (by have := hb.trans hbu; positivity : 0≤2*u),hs]

theorem motion_inner (x x' p : Euc d) :
    2*⟪x-x',x-p⟫ = ‖x-p‖^2-‖x'-p‖^2+‖x-x'‖^2 := by
  have he := norm_sub_sq_real (x-p) (x-x')
  rw [show x-p-(x-x')=x'-p by abel,real_inner_comm] at he
  linarith only [he]

theorem telescoping_risk (g B Z : ℕ → ℝ) (k : ℕ) (a : ℝ)
    (h : ∀ j<k,g j≤a+(B j-B (j+1))/2+Z j) :
    (∑ j∈range k,g j) ≤ (k:ℝ)*a+(B 0-B k)/2+∑ j∈range k,Z j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := ih (fun j hj ↦ h j (by omega))
    simp only [sum_range_succ,Nat.cast_succ]
    linarith only [e,h k (by omega)]

/-- Before the spatial split: the noise comparison is anchored at the
actual proximal point chosen from the starting state of this row. -/
theorem half_average_upper (o : ProxObjective H F) (U b : ℕ → Euc d) {u : ℕ} (hu : 0<u)
    (hmem : ∀ j<u,U j∈H) (hmot : ∀ j<u,‖U j-U (j+1)‖≤1)
    (hs : ∀ j<u,∀ q∈H,F (U j)+⟪b j,q-U j⟫-1/2≤F q) :
    let p := o.prox u (Nat.cast_pos.mpr hu) (U 0)
    F (iterateAverage u U) ≤ moreau o u (Nat.cast_pos.mpr hu) (U 0)+1+
      |∑ j∈range u,⟪b j-(U j-U (j+1)),U j-p⟫|/u := by
  intro p
  let B j := ‖U j-p‖^2
  let Z j := ⟪b j-(U j-U (j+1)),U j-p⟫
  have he j (hj : j<u) : F (U j)≤F p+1+(B j-B (j+1))/2+Z j := by
    have hp := hs j hj p (o.prox_spec (Nat.cast_pos.mpr hu) (U 0)).1
    rw [show p-U j=-(U j-p) by abel,inner_neg_right] at hp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmot j hj) 2
    dsimp [B,Z]; rw [inner_sub_left]
    linarith only [hp,hsq,motion_inner (U j) (U (j+1)) p]
  have hsum := telescoping_risk (fun j ↦ F (U j)) B Z u (F p+1) he
  have hj := iterateAverage_jensen o.convex hu hmem
  have hup : 0<(u:ℝ) := Nat.cast_pos.mpr hu
  rw [moreau,o.proxDisplacement_eq hup]
  refine hj.trans ((div_le_iff₀ hup).mpr ?_)
  change (∑ j∈range u,F (U j)) ≤ (F p+‖U 0-p‖^2/(2*u)+1+|∑ j∈range u,Z j|/u)*u
  have h' : (F p+‖U 0-p‖^2/(2*u)+1+|∑ j∈range u,Z j|/u)*u =
      (u:ℝ)*(F p+1)+B 0/2+|∑ j∈range u,Z j| := by dsimp [B]; field_simp; ring
  rw [h']; linarith only [hsum,show 0≤B u from sq_nonneg _,le_abs_self (∑ j∈range u,Z j)]

theorem upper_row (o : ProxObjective H F) (U b : ℕ → Euc d) {N : ℕ} (hN : 0<N)
    (hmem : ∀ j<N,U j∈H) (hmot : ∀ j<N,‖U j-U (j+1)‖≤1)
    (hs : ∀ j<N,∀ q∈H,F (U j)+⟪b j,q-U j⟫-1/2≤F q) :
    let u := (N+1)/2
    let p := o.prox (u:ℝ) (Nat.cast_pos.mpr (by dsimp [u]; omega)) (U 0)
    F (iterateAverage u U) ≤ moreau o ((N:ℝ)/8) (by positivity) (U N)+
      (‖U 0-U N‖^2/(2*((u:ℝ)-(N:ℝ)/8))+1+
        |∑ j∈range u,⟪b j-(U j-U (j+1)),U j-p⟫|/u) := by
  intro u p
  have hu : 0<u := by dsimp [u]; omega
  have hle : u≤N := by dsimp [u]; omega
  have hbu : (N:ℝ)/8<u := by
    have hh : N<8*u := by dsimp [u]; omega
    exact (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (show N<u*8 by omega))
  have h := half_average_upper o U b hu (fun j hj ↦ hmem j (hj.trans_le hle))
    (fun j hj ↦ hmot j (hj.trans_le hle)) (fun j hj ↦ hs j (hj.trans_le hle))
  have hsp := moreau_spatial_split o (by positivity : (0:ℝ)<N/8) hbu (U 0) (U N)
  linarith only [h,hsp]
end LastIterate.Refinement
