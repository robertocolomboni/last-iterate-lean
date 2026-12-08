module
public import LastIterate.Applications.ClassicalRuns
public import LastIterate.Lower.SharpFixed
public import LastIterate.Lower.MinimaxUpper
import all LastIterate.Lower.WorstCase

/-! At the two prescribed steps. In the extreme-confidence regime use the
pathwise cap on the last iterate, before taking probabilities. -/
@[expose] public section
namespace LastIterate.ClassicalSteps
open MeasureTheory Set Real WorstCase
variable {d n : ℕ} {D G C : ℝ} {b : Bool}
theorem tuned_mean_of_fixed (hc : FixedMean d C) (hn : 0<n) (hD : 0<D) (hG : 0<G)
    {A : Learner d n D G (D/(G*sqrt n))}
    (hr : ClassicalRun (η:=D/(G*sqrt n)) (D:=D) (G:=G) b hn A) (I : Instance d D G) :
    mean (η:=D/(G*sqrt n)) A I≤2*C*(D*G/sqrt n) := by
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hs := sqrt_pos.mpr hn'
  have hη := div_pos hD (mul_pos hG hs)
  apply (hc hn A hD hG hη (classical_admissible hη hr) I).trans_eq
  have hx : (n:ℝ)=sqrt n*sqrt n := (mul_self_sqrt hn'.le).symm
  conv_lhs => enter [2,1,2,1]; rw [hx]
  field_simp; ring

def TunedPAC (d : ℕ) (K : ℝ) := ∀ {D G δ : ℝ} {n : ℕ} {b : Bool} (hn : 0<n)
    (_ : 0<D) (_ : 0<G) (_ : 0<δ) (_ : δ<1),
    let η := D/(G*sqrt (n*log (exp 1/δ)))
    ∀ (A : Learner d n D G η) (_ : ClassicalRun (D:=D) (G:=G) (η:=η) b hn A)
    (I : Instance d D G),1-δ≤(experiment (η:=η) A I).real
      {w | perf (η:=η) A I w≤K*(D*G*min 1 (sqrt (log (exp 1/δ)/n)))}

theorem tuned_pac (hd : 0<d) : ∃ K : ℝ,0<K ∧ TunedPAC d K := by
  obtain ⟨P,hP,hh⟩ := last_iterate_confidence.{0,0}
  obtain ⟨C,hC,hp⟩ := fixed_probability hP hh hd
  let K := max 2 (2*C)
  have h₂ : 2≤K := le_max_left ..; have hK : 2*C≤K := le_max_right ..
  refine ⟨K,by linarith,?_⟩; intro D G δ n b hn hD hG hδ hd' η A hr I
  let t := log (exp 1/δ)
  have ht := log_delta hδ hd'
  have ht' : 0<t := zero_lt_one.trans_le ht
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hη := MinimaxUpper.pacStep_positive hn hD hG hδ hd'.le
  have hA := classical_admissible hη hr
  have hDG := mul_nonneg hD.le hG.le
  change 1-δ≤(experiment (η:=η) A I).real {w | perf (η:=η) A I w≤K*(D*G*min 1 (sqrt (t/n)))}
  by_cases hbig : (n:ℝ)≤t
  · have hone : 1≤sqrt (t/n) := Real.le_sqrt_of_sq_le (by simpa only [one_pow] using (one_le_div hn').mpr hbig)
    rw [min_eq_left hone,mul_one]
    have hnr : (n:ℝ)≤sqrt (n*t) := le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left hbig hn'.le])
    have her : n*η*G^2=D*G*(n/sqrt (n*t)) := by dsimp only [η,t]; field_simp
    have hu := mul_le_of_le_one_right hDG ((div_le_one (hn'.trans_le hnr)).mpr hnr)
    have hev : {w | perf (η:=η) A I w≤K*(D*G)} =ᵐ[experiment (η:=η) A I] univ := by
      filter_upwards [deterministic_cap hA hη.le hG.le I] with w hw
      have hh' := hw.2
      rw [her] at hh'
      simp [show perf (η:=η) A I w≤K*(D*G) by linarith only [hh',hu,mul_le_mul_of_nonneg_right h₂ hDG]]
    rw [measureReal_congr hev,probReal_univ];linarith
  · have hsmall : sqrt (t/n)≤1 := (sqrt_le_one).mpr ((div_le_one hn').mpr (le_of_not_ge hbig))
    rw [min_eq_right hsmall]
    have h₁ := sqrt_pos.mpr hn'; have h₂' := sqrt_pos.mpr ht'
    have e₁ : D^2/(n*η)+η*G^2*t=2*(D*G*sqrt (t/n)) := by
      change D^2/(n*(D/(G*sqrt (n*t))))+(D/(G*sqrt (n*t)))*G^2*t=_
      rw [sqrt_mul hn'.le,sqrt_div ht'.le]
      field_simp
      nlinarith only [mul_self_sqrt hn'.le,mul_self_sqrt ht'.le]
    apply (hp hn A hG hη hA hδ hd' I).trans
    refine measureReal_mono ?_ (measure_ne_top _ _); intro w hw
    change perf (η:=η) A I w ≤ K*(D*G*sqrt (t/n))
    change perf (η:=η) A I w ≤ C*(D^2/(n*η)+η*G^2*t) at hw
    apply hw.trans; change C*(D^2/(n*η)+η*G^2*t)≤_
    rw [e₁,←mul_assoc,mul_comm C 2]
    exact mul_le_mul_of_nonneg_right hK (mul_nonneg hDG (sqrt_nonneg _))
end LastIterate.ClassicalSteps
