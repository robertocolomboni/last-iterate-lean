module
public import LastIterate.Refinement.LagNorms
public import LastIterate.Refinement.PairAssembly
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Set Real Finset MeasureTheory
open scoped BigOperators RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω} {G : Filtration ℕ mΩ}
    {H : Set (Euc d)} {F : Euc d → ℝ}

theorem row_scalar_charge {D m v y A B C E : ℝ}
    (hD : 0≤D) (hv0 : 0≤v) (hv : v≤2*D) (hy : y≤m+v)
    (hC : C≤2*D^2+1+A) (hE : E≤16*D^2+1/2+(2*y*D+2*B+D^2+1)) :
    3*D*m+(v^2/2+6*(C+E)) ≤ 200*(1+D^2+m^4+A^2+B^2) := by
  have hv2 := pow_le_pow_left₀ hv0 hv 2
  have hy' := mul_le_mul_of_nonneg_right (hy.trans (add_le_add_right hv _)) hD
  nlinarith only [hC,hE,hv2,hy',sq_nonneg (D-m),sq_nonneg (m^2-1/2),
    sq_nonneg (A-1/2),sq_nonneg (B-1/2),sq_nonneg D,sq_nonneg (m^2),sq_nonneg A,sq_nonneg B]

@[expose] noncomputable def upperScalar (o : ProxObjective H F) (G : Filtration ℕ mΩ) (P : Measure Ω)
    (X : ℕ → Ω → Euc d) (n N : ℕ) (hp : 0<N) : Ω → ℝ :=
  let u := (N+1)/2
  scalarRowSum G P X (n-N) u (fun _ ↦ 1)
    (fun w ↦ o.prox (u:ℝ) (Nat.cast_pos.mpr (by dsimp [u]; omega)) (X (n-N) w))
@[expose] noncomputable def lowerScalar (G : Filtration ℕ mΩ) (P : Measure Ω)
    (X : ℕ → Ω → Euc d) (n N : ℕ) : Ω → ℝ :=
  scalarRowSum G P X (n-N) N (runningWeight N) (X (n-N))

theorem local_charge_majorant (o : ProxObjective H F) (X : ℕ → Ω → Euc d) (w : Ω) {N : ℕ} (hp : 0<N) (hn : N≤n) :
    let u := (N+1)/2
    let R := rowRadius o X n N w
    let m := noiseMean G P X n N w
    let C := upperRowError o G P X n
    let E := lowerRowError G P X n
    terminalCost G P X n N w+GridRecords.supportCost X n N C E w ≤
      200*(1+R^2/N+‖m‖^4+(upperScalar o G P X n N hp w)^2/(u:ℝ)^2+
        (lowerScalar G P X n N w)^2/(N:ℝ)^2) := by
  intro u R m C E
  let D := lagDiameter X n N w
  let r := sqrt (N:ℝ)
  let d' := D/r
  let v := lagVector X n N w
  let y := lagResidual G P X n N w
  let A := |upperScalar o G P X n N hp w|/(u:ℝ)
  let B := |lowerScalar G P X n N w|/(N:ℝ)
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr hp
  have hr : 0<r := sqrt_pos.mpr hN
  have hr2 : r^2=(N:ℝ) := sq_sqrt hN.le
  have hu : 0<(u:ℝ) := Nat.cast_pos.mpr (by dsimp [u]; omega)
  have hNu : (N:ℝ)/2≤u := (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show N≤u*2 by dsimp [u]; omega))
  have hω := row_weight_bounds hp
  have hω0 : 0<rowWeight N := (half_pos hN).trans_le hω.1
  have hD : 0≤D := (norm_nonneg _).trans (lagDiameter_spec X n N w (Nat.zero_le N))
  have hd : 0≤d' := div_nonneg hD hr.le
  have hc : ‖X (n-N) w-X n w‖≤D := by
    have h := lagDiameter_spec X n N w (le_refl N); rw [Nat.sub_add_cancel hn,norm_sub_rev] at h; exact h
  have hd2 : d'^2=D^2/N := by dsimp [d']; rw [div_pow,hr2]
  have hC : C N w≤2*d'^2+1+A := by
    have hden : 0<2*((u:ℝ)-N/8) := by linarith
    have hsp : ‖X (n-N) w-X n w‖^2/(2*((u:ℝ)-N/8)) ≤ 2*d'^2 := by
      rw [hd2,← mul_div_assoc,div_le_div_iff₀ hden hN]
      nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) hN.le,
        mul_le_mul_of_nonneg_left hNu (sq_nonneg D),mul_nonneg hN.le (sq_nonneg D)]
    simpa [C,upperRowError,A,upperScalar,scalarRowSum,u,show 0<(((N+1)/2:ℕ):ℝ) from hu] using
      add_le_add (add_le_add hsp (le_rfl: (1:ℝ)≤1)) (le_rfl : A≤A)
  have hE : E N w≤16*d'^2+1/2+(2*‖y‖*d'+2*B+d'^2+1) := by
    let Z := |lowerScalar G P X n N w|
    let L := r*‖y‖*D+Z+(D^2+N)/2
    have hL : 0≤L := by dsimp [L,Z]; positivity
    have hdiv : L/rowWeight N ≤ L/((N:ℝ)/2) :=
      div_le_div_of_nonneg_left hL (half_pos hN) hω.1
    have he : L/((N:ℝ)/2)=2*‖y‖*d'+2*B+d'^2+1 := by
      dsimp only [d',B,L,Z]; rw [← hr2]; field_simp; ring
    refine le_trans ?_ (add_le_add (le_rfl : 16*d'^2+1/2≤_) (hdiv.trans_eq he))
    dsimp only [E,lowerRowError,L,Z,lowerScalar,scalarRowSum,y,r,D]
    rw [hd2]; dsimp [D]; ring_nf; exact le_rfl
  have hv : ‖v‖≤2*d' := by simpa [d',r,D,v,mul_div_assoc] using lagVector_diameter X hp hn w
  have hterm : terminalCost G P X n N w≤3*d'*‖m‖ := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity : 0≤3/r)) (norm_nonneg m)
    simpa [terminalCost,r,m,d',mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv,norm_sub_rev (X n w) (X (n-N) w)] using h1
  have hb := row_scalar_charge hd (norm_nonneg v) hv (norm_sub_le m v) hC hE
  have hR : D≤R := by
    apply le_add_of_nonneg_right; rw [o.proxDisplacement_eq hN]; exact norm_nonneg _
  have hradius := div_le_div_of_nonneg_right (pow_le_pow_left₀ hD hR 2) hN.le
  rw [hd2] at hb; simp only [A,B,div_pow,sq_abs] at hb
  change _+ (‖v‖^2/2+6*(C N w+E N w))≤_
  linarith only [hterm,hb,hradius]
end LastIterate.Refinement
