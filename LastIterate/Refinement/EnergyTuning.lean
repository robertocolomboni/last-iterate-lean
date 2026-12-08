module
public import LastIterate.Refinement.PreEnergy
public import LastIterate.Refinement.ManyIntervals
/-! The real-to-integer count and positive-dimension calibration of
the actual numerical preBound. All constants depend only on the two
radius moments and the interval/count-span constant. -/
public section
namespace LastIterate.Refinement
open Real
@[expose] noncomputable def energyFactor (A K L : ℝ) : ℝ :=
  8*sqrt (max 1 L)*A + (discardFactor L+(162+800*(81+13*K)))+
  2*sqrt (2*(162+1000*(81+13*K)))
@[expose] noncomputable def energyConstant (A K L : ℝ) : ℝ :=
  5000*(max 1 A)^2*energyFactor (max 1 A) K L
theorem energy_factor_nonneg {A K L : ℝ} (ha : 0≤A) (hk : 0≤K) (hl : 0≤L) : 0≤energyFactor A K L := by
  dsimp [energyFactor,discardFactor]; positivity

theorem preBound_profile {R B cap d : ℕ} (hR : 2≤R) {A K L : ℝ}
    (hA : 0≤A) (hK : 0≤K) (hL : 0≤L) (hB : (B:ℝ)≤A*d) :
    preBound d R B cap K L ≤ energyFactor A K L*((d:ℝ)*log (2*(R:ℝ))+cap+(R:ℝ)^2*sqrt ((cap:ℝ)*d*log (1+(cap:ℝ)/d))) := by
  let a := 8*sqrt (max 1 L)*A
  let b := discardFactor L+(162+800*(81+13*K))
  let c := 2*sqrt (2*(162+1000*(81+13*K)))
  let M := (cap:ℝ)*d*log (1+(cap:ℝ)/d)
  have hR' : (2:ℝ)≤R := by exact_mod_cast hR
  have hr : 0<(R:ℝ) := by linarith
  have hlog : 0≤log (2*(R:ℝ)) := log_nonneg (by linarith)
  have hld : 0≤log (1+(cap:ℝ)/d) := log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg cap (α:=ℝ)) (Nat.cast_nonneg d)])
  have hm : 0≤M := by dsimp [M]; positivity
  have hq : 0≤discardFactor L := by dsimp [discardFactor]; positivity
  have hz : log (2*(R:ℝ))≤(R:ℝ)^2 := by nlinarith only [log_le_sub_one_of_pos (by positivity : 0<2*(R:ℝ)),sq_nonneg ((R:ℝ)-1)]
  have he : 8*log (2*(R:ℝ))*sqrt (max 1 L)*B ≤ a*((d:ℝ)*log (2*(R:ℝ))) := by
    exact (mul_le_mul_of_nonneg_left hB (by positivity : 0≤8*log (2*(R:ℝ))*sqrt (max 1 L))).trans_eq (by dsimp [a]; ring)
  have hdi : discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2 ≤ discardFactor L :=
    (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hz hq)
  have hd : (discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2)*cap+(162+800*(81+13*K))*cap≤b*cap := by
    exact (add_le_add (mul_le_mul_of_nonneg_right hdi (Nat.cast_nonneg cap)) (le_refl ((162+800*(81+13*K))*cap))).trans_eq (by dsimp [b]; ring)
  let C := 162+1000*(81+13*K)
  have hC : 0≤C := by dsimp [C]; positivity
  have heq : (2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*(C*cap)=(2*C)*((R:ℝ)^2*M) := by dsimp [M]; ring
  have hmat : 2*R*sqrt ((2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*(C*cap))=c*((R:ℝ)^2*sqrt M) := by
    rw [heq,sqrt_mul (by positivity),sqrt_mul (sq_nonneg _),sqrt_sq hr.le]
    dsimp [c,C]; ring
  have ha' : 0≤a := by dsimp [a]; positivity
  have hb' : 0≤b := by dsimp [b]; positivity
  have hc' : 0≤c := by dsimp [c]; positivity
  have hfac : energyFactor A K L=a+b+c := rfl
  let f := energyFactor A K L
  have h₁ : a≤f := by dsimp [f]; rw [hfac]; linarith
  have h₂ : b≤f := by dsimp [f]; rw [hfac]; linarith
  have h₃ : c≤f := by dsimp [f]; rw [hfac]; linarith
  have hmain : preBound d R B cap K L≤a*((d:ℝ)*log (2*(R:ℝ)))+b*cap+c*((R:ℝ)^2*sqrt M) := by
    dsimp only [preBound]; rw [show 162+1000*(81+13*K)=C from rfl,hmat]
    linarith only [he,hd]
  refine hmain.trans ?_
  change _≤f*(_+_+_)
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity)) (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_right h₃ (by positivity))

@[expose] noncomputable def countCap (d R : ℕ) (A : ℝ) : ℕ := ⌊(A*d)*(1+A*d/(2*log R))⌋₊
theorem countCap_size {d R : ℕ} (hR : 2≤R) {A : ℝ} (ha : 1≤A) :
    (countCap d R A:ℝ) ≤ A^2*((d:ℝ)+(d:ℝ)^2/log R) := by
  have hl := log_pos (by exact_mod_cast (show 1<R by omega) : (1:ℝ)<R)
  have hA := zero_le_one.trans ha
  apply (Nat.floor_le (by positivity : 0≤(A*d)*(1+A*d/(2*log R)))).trans
  have h₁ := mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg d (α:=ℝ)) hl.le)
  apply (le_of_mul_le_mul_right (a:=log R) ?_ hl)
  field_simp
  nlinarith only [h₁,mul_nonneg hA (sq_nonneg (d:ℝ))]
end LastIterate.Refinement
