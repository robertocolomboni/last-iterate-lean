module
public import LastIterate.Illustrations.Dimension
public import LastIterate.Spectral.Global
import all LastIterate.Lower.WorstCase
/-! Introduction, "Dependence on dimension": compare the rates *on the same
worst-case performance*, with constants independent of n,D,G. -/
@[expose] public section
namespace LastIterate.Illustrations
open Set Real Dimension Spectral WorstCase ClassicalSteps LastIterate.Localization
noncomputable section
def bestSelected (d : ℕ) {n : ℕ} (hn : 0<n) (D G : ℝ) : ℝ :=
  sInf (selectedWorst d hn D G '' Ioi 0)

theorem best_sandwich {K : ℝ} (upper : GlobalRate.{0,0} K) {n d : ℕ}
    (hd : 0<d) (hn : 0<n) {D G : ℝ} (hD : 0<D) (hG : 0<G) :
    (1/1600:ℝ)*(D*G*sqrt (height d n/n)) ≤ bestSelected d hn D G ∧
    bestSelected d hn D G ≤ K*(D*G*sqrt (horizonFactor d n/n)) := by
  refine ⟨physical_best_step hd hn hD hG,?_⟩
  let B := horizonFactor d n
  let η := D/(G*sqrt (n*B))
  have hb : 0<B := lt_min (both_factors_pos hd hn).1 (both_factors_pos hd hn).2
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hη : 0<η := div_pos hD (mul_pos hG (sqrt_pos.mpr (mul_pos hn' hb)))
  obtain ⟨X,_⟩ := full_witness hd hn hD hG hη
  let I₀ := X.populationInstance hG.le
  let S₀ := X.family hG.le
  apply le_trans (b := selectedWorst d hn D G η)
  · refine csInf_le (s := selectedWorst d hn D G '' Ioi 0) ?_ ⟨η,hη,rfl⟩
    refine ⟨(1/1600:ℝ)*(D*G*sqrt (height d n/n)),?_⟩
    rintro _ ⟨θ,hθ,rfl⟩
    obtain ⟨Y,hy⟩ := physical_tuned_witness hd hn hD hG hθ
    exact hy.trans ((Y.selected_mean hn hG.le).ge.trans (mean_le_selectedWorst _ hn hθ hG.le _))
  · unfold selectedWorst
    refine csSup_le ?_ ?_
    · exact ⟨_,S₀,rfl⟩
    rintro _ ⟨S,rfl⟩
    unfold worstMean
    refine csSup_le ?_ ?_
    · exact ⟨_,I₀,rfl⟩
    rintro _ ⟨I,rfl⟩
    have hr := finite_sample_run (classical_admissible hη (selected_run (D:=D) S hn hG.le)) I
    have hl := I.data
    rw [ambient_meas] at hr hl
    exact (upper hr hl hη hG I.convex I.closed I.attained I.within hd hn).2 rfl

theorem matching_regimes : ∃ K : ℝ,0<K ∧ ∀ {d n : ℕ} (_hd : 0<d) (hn : 0<n)
    {D G : ℝ} (_ : 0<D) (_ : 0<G),
    let R := bestSelected d hn D G
    ((1/1600:ℝ)*(D*G/sqrt n) ≤ R ∧ R ≤ K*(D*G*sqrt (dimPenalty d)/sqrt n)) ∧
    ∀ c : ℝ, 0<c → c≤1 → c*(1+log n)≤d →
      (1/1600:ℝ)*(D*G*sqrt (c*(1+log n)/n)) ≤ R ∧
        R ≤ K*(D*G*sqrt ((1+log n)/n)) := by
  obtain ⟨K,hK,hU⟩ := spectral_global.{0,0}
  refine ⟨K,hK,?_⟩
  intro d n hd hn D G hD hG R
  obtain ⟨lo,hi⟩ := best_sandwich hU hd hn hD hG
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have ht := log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ)≤n)
  have hDG := (mul_pos hD hG).le
  have up (b : ℝ) (hh : horizonFactor d n≤b) : R≤K*(D*G*sqrt (b/n)) :=
    hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (div_le_div_of_nonneg_right hh hn'.le)) hDG) hK.le)
  have low (b : ℝ) (hh : b≤height d n) : (1/1600:ℝ)*(D*G*sqrt (b/n))≤R :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (div_le_div_of_nonneg_right hh hn'.le)) hDG) (by norm_num : (0:ℝ)≤1/1600)).trans lo
  have h₁ := low 1 (height_one hd (Nat.one_le_cast.mpr hn))
  have h₂ := up (dimPenalty d) (min_le_left ..)
  rw [sqrt_div zero_le_one,sqrt_one] at h₁
  rw [sqrt_div (both_factors_pos hd hn).1.le,← mul_div_assoc] at h₂
  refine ⟨⟨?_,h₂⟩,?_⟩
  · simpa only [div_eq_mul_inv,one_mul] using h₁
  · intro c _ hc hlarge
    exact ⟨low _ (le_min hlarge (mul_le_of_le_one_left (by linarith only [ht]) hc)),
      up _ ((min_le_right ..).trans (add_le_add_right (profile_pos_le hd' ht).2 1))⟩
end
end LastIterate.Illustrations
