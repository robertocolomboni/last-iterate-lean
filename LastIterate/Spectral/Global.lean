module
public import LastIterate.Spectral.Horizon
/-! The dimension/horizon corollary, on the original (possibly
unbounded) domain, with the same universal constant at the tuned step. -/
@[expose] public section
namespace LastIterate.Spectral
open Set Real MeasureTheory Signs Refinement LastIterate.Localization
universe u v
noncomputable def horizonFactor (d n : ℕ) : ℝ :=
  min (dimPenalty d) (1+profile d (log n))
theorem both_factors_pos {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    0<dimPenalty d ∧ 0<1+profile d (log n) := by
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hl : 0<log (exp 1*d) := log_pos (by
    have he := one_lt_exp_iff.mpr (show (0:ℝ)<1 by norm_num)
    exact he.trans_le (le_mul_of_one_le_right (exp_pos _).le (Nat.one_le_cast.mpr hd)))
  exact ⟨div_pos (sq_pos_of_pos hd') hl,add_pos_of_pos_of_nonneg zero_lt_one
    (profile_pos_le hd' (log_nonneg (Nat.one_le_cast.mpr hn))).1⟩
theorem tuned_balance {N B D G : ℝ} (hn : 0<N) (hb : 0<B) (hD : 0<D) (hG : 0<G) :
    let η := D/(G*sqrt (N*B))
    D^2/(N*η)+η*G^2*B=2*(D*G*sqrt (B/N)) := by
  intro η
  have hs := sqrt_pos.mpr hn;have ht := sqrt_pos.mpr hb
  dsimp [η]
  rw [sqrt_mul hn.le,sqrt_div hb.le]
  field_simp
  nlinarith only [mul_self_sqrt hn.le,mul_self_sqrt hb.le]

def GlobalRate (K : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {G η D : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
    (_ : FiniteSampleRun P μ H loss η G n x₀ seed W z) (_ : PopulationLossOn H μ loss G)
    (_ : 0<η) (_ : 0<G) (_ : Convex ℝ H) (_ : IsClosed H)
    (_ : ∃ u∈H,IsMinOn (populationRisk μ loss) H u)
    (_ : Metric.infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D) (_ : 0<d) (_ : 0<n),
    let B := horizonFactor d n
    let E := ∫ w,excessRisk H μ loss (W n w) ∂P
    E≤K*min (D*G+n*η*G^2) (D^2/(n*η)+η*G^2*B) ∧
      (η=D/(G*sqrt (n*B)) → E≤K*(D*G*sqrt (B/n)))

theorem spectral_global : ∃ K : ℝ,0<K ∧ GlobalRate.{u,v} K := by
  obtain ⟨A,hA,main⟩ := last_iterate_expected.{u,v}
  let K := max A (1+2*cutConstant)
  have h₁ : 1≤K := le_trans (by linarith only [cut_pos] : 1≤1+2*cutConstant) (le_max_right ..)
  have hK := zero_lt_one.trans_le h₁
  refine ⟨2*K,by positivity,?_⟩
  intro Ω Z mΩ mZ d n H μ hμ loss P hP G η D seed W z x₀ run p hη hG hH hc ha hdist hd hn B E
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hD := (Metric.infDist_nonneg (x:= (x₀:RowVector d)) (s:=riskMinimizers H μ loss)).trans hdist
  have ⟨hdp,hpr⟩ := both_factors_pos hd hn
  have hB : 0<B := lt_min hdp hpr
  let M := D^2/(n*η)
  let V := η*G^2
  let R := D*G+n*η*G^2
  have hM : 0≤M := by dsimp [M];positivity
  have hV : 0<V := by dsimp [V];positivity
  have hR : 0≤R := by dsimp [R];positivity
  have hcap : E≤K*R := (terminal_gap_cap run p hη hG hc ha hdist).2.trans (le_mul_of_one_le_left hR h₁)
  have hmean : E≤K*(M+V*dimPenalty d) := (main run p hη hG hH hc ha hdist hd hn).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (add_nonneg hM (mul_nonneg hV.le hdp.le)))
  have hhor : E≤K*(M+V*(1+profile d (log n))) := (horizon_original run p hη hG hH hc ha hdist hd hn).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (add_nonneg hM (mul_nonneg hV.le hpr.le)))
  have both : E≤K*(M+V*B) := by
    rcases le_total (dimPenalty d) (1+profile d (log n)) with h|h
    · simpa only [B,horizonFactor,min_eq_left h] using hmean
    · simpa only [B,horizonFactor,min_eq_right h] using hhor
  have hmn : E≤K*min R (M+V*B) := by
    rcases le_total R (M+V*B) with h|h
    · simpa only [min_eq_left h] using hcap
    · simpa only [min_eq_right h] using both
  refine ⟨hmn.trans (mul_le_mul_of_nonneg_right (by linarith only [hK] : K≤2*K)
    (le_min hR (add_nonneg hM (mul_nonneg hV.le hB.le)))),?_⟩
  intro heta
  have hs := sqrt_pos.mpr (mul_pos hn' hB)
  have hD' : 0<D := (div_pos_iff_of_pos_right (mul_pos hG hs)).mp (heta ▸ hη)
  have he : M+V*B=2*(D*G*sqrt (B/n)) := by
    dsimp only [M,V];rw [heta];exact tuned_balance hn' hB hD' hG
  exact both.trans_eq (by rw [he];ring)
end LastIterate.Spectral
