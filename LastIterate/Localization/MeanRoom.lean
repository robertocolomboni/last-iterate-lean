module

public import LastIterate.Localization.SecondMoment
public import LastIterate.Normalization.MeanTransfer
public import LastIterate.Refinement.Discard

/-! Control the cost of localization in the refined expectation proof,
using radius proportional to sqrt(log(e d)) and the true L² penalty. -/

public section
namespace LastIterate.Localization
open Set Real MeasureTheory

@[expose] noncomputable def dimPenalty (d : ℕ) : ℝ := (d:ℝ)^2/log (exp 1*d)

theorem localization_mean_room {d n : ℕ} (hd : 0<d) (hn : 0<n) {D η G : ℝ} (hD : 0≤D) (hη : 0<η) (hG : 0<G) :
    let a := 32*sqrt (log (exp 1*d))
    let r := 2*D+a*(η*G)*sqrt n
    2≤a ∧ 0<r ∧ exp (-(9/512)*a^2)≤(1/(d:ℝ)^2)^2 ∧
      (2*r)^2/(n*η)+η*G^2*dimPenalty d≤8193*(D^2/(n*η)+η*G^2*dimPenalty d) ∧
      (D^2/(n*η)+(d:ℝ)^2*η*G^2)*(1/(d:ℝ)^2)≤D^2/(n*η)+η*G^2*dimPenalty d := by
  intro a r
  let L := log (exp 1*d)
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hn₀ : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hl : L=1+log d := by dsimp only [L];rw [log_mul (exp_pos _).ne' hd₀.ne',log_exp]
  have hL₁ : 1≤L := by rw [hl];linarith only [log_nonneg hd₁]
  have hL : 0<L := by linarith only [hL₁]
  have hLd : L≤d := by rw [hl];linarith only [log_le_sub_one_of_pos hd₀]
  have hp : L≤dimPenalty d := (le_div_iff₀ hL).mpr (by nlinarith only [pow_le_pow_left₀ hL.le hLd 2])
  have hsq : a^2=1024*L := by change (32*sqrt L)^2=_;rw [mul_pow,sq_sqrt hL.le];norm_num
  have ha : 2≤a := by
    have hs : 1≤sqrt L := by simpa using sqrt_le_sqrt hL₁
    change 2≤32*sqrt L;linarith
  have hr : 0<r := by dsimp only [r];positivity
  have hex : exp (-(9/512)*a^2)≤(1/(d:ℝ)^2)^2 := by
    refine (exp_le_exp.mpr (show -(9/512)*a^2≤-(4*log d) by rw [hsq,hl];linarith only [log_nonneg hd₁])).trans_eq ?_
    rw [exp_neg,show (4:ℝ)*log d=log ((d:ℝ)^4) by rw [log_pow];norm_num,exp_log (by positivity)]
    ring
  have hrb : (2*r)^2≤32*D^2+8*a^2*(η*G)^2*n := by
    dsimp only [r]
    have heq : 8*a^2*(η*G)^2*n=8*(a*(η*G)*sqrt n)^2 := by linear_combination -(8*a^2*(η*G)^2)*sq_sqrt hn₀.le
    rw [heq]
    nlinarith only [sq_nonneg (2*D-a*(η*G)*sqrt n)]
  have hrq : (2*r)^2/(n*η)≤32*(D^2/(n*η))+8192*η*G^2*L := by
    apply (div_le_iff₀ (mul_pos hn₀ hη)).mpr
    rw [hsq] at hrb
    refine hrb.trans_eq ?_;field_simp;ring
  refine ⟨ha,hr,hex,?_,?_⟩
  · linarith only [hrq,mul_le_mul_of_nonneg_left hp (show 0≤8192*η*G^2 by positivity),show 0≤D^2/(n*η) by positivity]
  · have h₁ : 1/(d:ℝ)^2≤1 := (one_div_le_one_div_of_le (by norm_num : 0<(1:ℝ)) (one_le_pow₀ hd₁)).trans_eq (by norm_num)
    have h₂ : (d:ℝ)^2*η*G^2*(1/(d:ℝ)^2)=η*G^2 := by field_simp
    rw [add_mul,h₂]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left h₁ (show 0≤D^2/(n*η) by positivity))
      (le_mul_of_one_le_right (by positivity) (hL₁.trans hp))

theorem coupled_mean_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hx : ∀ w,0≤X w) (hY : Integrable Y P) (hy : ∀ w,0≤Y w)
    {I : Set Ω} (hm : MeasurableSet I) (he : ∀ w∈I,X w=Y w) :
    ∫ w,X w ∂P≤(∫ w,Y w ∂P)+sqrt (∫ w,(X w)^2 ∂P)*sqrt (P.real Iᶜ) := by
  rw [← integral_add_compl hm (hX.integrable (by norm_num))]
  refine add_le_add ?_ (Refinement.event_cauchy hX hx hm.compl)
  rw [show (∫ w in I,X w ∂P)=∫ w in I,Y w ∂P by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := P) hm] with w hw using he w hw]
  exact setIntegral_le_integral hY (.of_forall hy)

end LastIterate.Localization

