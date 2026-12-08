module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The confidence choice epsilon=delta/4 and the base-two ceiling are
the paper's; the unspecified universal constant can be taken to be 36. -/
@[expose] public section
namespace LastIterate.Scalar
open Real

theorem scalar_calibration {B G η N δ : ℝ} (hB : 0<B) (hG : 0<G) (hη : 0<η) (hN : 0<N)
    (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ (r : ℝ) (k : ℕ), 0≤r ∧ exp (-r^2/(2*N*(B*G)^2))+(1/2:ℝ)^k ≤ δ/2 ∧
    B^2/(2*N*η)+(5/2)*η*G^2+r/N+6*k*(η*G^2) ≤ 36*(B^2/(N*η)+η*G^2*log (exp 1/δ)) := by
  let D := log (exp 1/δ)
  let t := log (4/δ)
  have hlog := log_nonpos hδ.le hδ1.le
  have hD : 1≤D := by dsimp [D]; rw [log_div (exp_pos _).ne' hδ.ne',log_exp]; linarith
  have hg : log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; push_cast; linarith only [log_two_lt_d9.le]
  have ht : 0≤t := log_nonneg ((one_le_div hδ).mpr (by linarith))
  have htD : t≤2*D := by
    dsimp [t,D]; rw [log_div (by norm_num : (4:ℝ)≠0) hδ.ne',log_div (exp_pos _).ne' hδ.ne',log_exp]
    linarith
  have hl : (1/2:ℝ)<log 2 := by linarith only [log_two_gt_d9]
  have hl0 : 0<log (2:ℝ) := by linarith
  let k := ⌈t/log 2⌉₊
  have hkc : t/log 2 ≤ k := Nat.le_ceil _
  have hku : (k:ℝ)<t/log 2+1 := Nat.ceil_lt_add_one (div_nonneg ht hl0.le)
  have hkd : (k:ℝ)≤5*D := by
    have hdiv : t/log 2 ≤ 2*t := (div_le_iff₀ hl0).mpr (by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hl.le)])
    linarith
  have hkprob : (1/2:ℝ)^k ≤ δ/4 := by
    calc _ = exp (k*(-log 2)) := by rw [exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2)]; norm_num
         _ ≤ exp (-t) := exp_le_exp.mpr (by linarith only [(div_le_iff₀ hl0).mp hkc])
         _ = _ := by rw [exp_neg,exp_log (by positivity : 0<4/δ)]; simp
  let r := B*G*sqrt (2*N*t)
  have hs := sq_sqrt (by positivity : 0≤2*N*t)
  have hr : 0≤r := by dsimp [r]; positivity
  have hprob : exp (-r^2/(2*N*(B*G)^2))=δ/4 := by
    rw [show -r^2/(2*N*(B*G)^2) = -t by dsimp [r]; rw [mul_pow,hs]; field_simp]
    rw [exp_neg,exp_log (by positivity : 0<4/δ)]; simp
  refine ⟨r,k,hr,by rw [hprob]; linarith only [hkprob],?_⟩
  have hc : r/N ≤ B^2/(2*N*η)+η*G^2*t := by
    have hsq := sq_nonneg (B-η*G*sqrt (2*N*t))
    have hid : (η*G*sqrt (2*N*t))^2 = (η*G)^2*(2*N*t) := by rw [mul_pow,hs]
    dsimp [r]; field_simp; nlinarith only [hsq,hid]
  have hb0 : 0≤B^2/(N*η) := by positivity
  have hhalf : B^2/(2*N*η)=(B^2/(N*η))/2 := by ring
  change _ ≤ 36*(_+η*G^2*D)
  rw [hhalf] at hc ⊢
  nlinarith only [hc,hb0,mul_nonneg hη.le (sq_nonneg G),mul_le_mul_of_nonneg_left htD (by positivity : 0≤η*G^2),
    mul_le_mul_of_nonneg_left hkd (by positivity : 0≤η*G^2),
    mul_le_mul_of_nonneg_left hD (by positivity : 0≤η*G^2)]

end LastIterate.Scalar
