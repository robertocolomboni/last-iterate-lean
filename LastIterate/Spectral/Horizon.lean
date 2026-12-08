module
public import LastIterate.Spectral.InitialWindow
/-! Restore the original loss units and replace log(n+1) by log n,
including n=1, where the latter logarithm is zero. -/
@[expose] public section
namespace LastIterate.Spectral
open Set Filter Real MeasureTheory Signs Refinement
theorem profile_successor {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    profile d (log ((n:ℝ)+1))≤1+2*profile d (log n) := by
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ht := log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ)≤n)
  by_cases h : n=1
  · subst n;simp only [Nat.cast_one,log_one,profile,zero_div,mul_zero,add_zero]
    exact (profile_pos_le hd' (log_nonneg (by norm_num : (1:ℝ)≤1+1))).2.trans
      (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+1)])
  have hn₂ : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have hlog := log_le_log (by positivity : (0:ℝ)<n+1)
    (show (n:ℝ)+1≤(n:ℝ)^2 by nlinarith only [hn₂,sq_nonneg ((n:ℝ)-2)])
  rw [log_pow] at hlog
  have h₁ := profile_mono hd' (log_nonneg (by linarith only [hn'.le] : (1:ℝ)≤(n:ℝ)+1)) hlog
  exact h₁.trans ((profile_double hd' ht).trans (by linarith))

theorem horizon_original {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {G η D : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) (p : PopulationLossOn H μ loss G)
    (hη : 0<η) (hG : 0<G) (hH : Convex ℝ H) (hc : IsClosed H)
    (ha : ∃ u∈H,IsMinOn (populationRisk μ loss) H u)
    (hdist : Metric.infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D) (hd : 0<d) (hn : 0<n) :
    (∫ w,excessRisk H μ loss (W n w) ∂P)≤
        (1+2*cutConstant)*(D^2/(n*η)+η*G^2*(1+profile d (log n))) := by
  obtain ⟨ham,he,hs⟩ := unit_minimizers hG ha
  have h := window_terminal zero_cut (unit_run run hG) (unit_population p hG) (mul_pos hη hG) hH hc ham (hs ▸ hdist) hd hn
  simp only [excessRisk,unit_risk,he,←sub_div,integral_div] at h
  have hu := (div_le_iff₀ hG).mp h
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have e : (D^2/(2*((n:ℝ)+1)*(η*G))+η*G/2+η*G*cutConstant*profile d (log ((n:ℝ)+1)))*G =
    D^2/(2*((n:ℝ)+1)*η)+η*G^2/2+η*G^2*cutConstant*profile d (log ((n:ℝ)+1)) := by
    field_simp
  rw [e] at hu
  have hden := div_le_div_of_nonneg_left (sq_nonneg D) (mul_pos hn' hη)
    (show (n:ℝ)*η≤2*((n:ℝ)+1)*η by nlinarith only [mul_nonneg hn'.le hη.le,hη.le])
  have ht := (profile_pos_le (Nat.cast_pos.mpr hd) (log_nonneg (Nat.one_le_cast.mpr hn))).1
  have hp := mul_le_mul_of_nonneg_left (profile_successor hd hn) (mul_nonneg (mul_nonneg hη.le (sq_nonneg G)) cut_pos.le)
  apply hu.trans
  nlinarith only [hden,hp,mul_nonneg cut_pos.le (show 0≤D^2/(n*η) by positivity),
    mul_nonneg (mul_nonneg hη.le (sq_nonneg G)) ht,mul_nonneg (mul_nonneg hη.le (sq_nonneg G)) cut_pos.le,
    mul_nonneg hη.le (sq_nonneg G)]
end LastIterate.Spectral
