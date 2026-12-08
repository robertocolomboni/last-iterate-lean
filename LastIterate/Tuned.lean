module
public import LastIterate.MainModels
public import LastIterate.Spectral.Global
/-! The prescribed fixed-dimensional tuning in the introduction, for
every actual one-step experiment, not only the named classical methods. -/
@[expose] public section
namespace LastIterate
open Set MeasureTheory Real Signs LastIterate.Localization
universe u v
def TunedRates (d : ℕ) (K : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {G η D : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
    (_ : FiniteSampleRun P μ H loss η G n x₀ seed W z) (_ : PopulationLossOn H μ loss G)
    (_ : 0<D) (_ : 0<G) (_ : Convex ℝ H) (_ : IsClosed H) (_ : ∃ u∈H,IsMinOn (populationRisk μ loss) H u)
    (_ : Metric.infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D) (_ : 0<n),
    let X := fun w ↦ excessRisk H μ loss (W n w)
    (η=D/(G*sqrt n) → (∫ w,X w ∂P)≤K*(D*G/sqrt n)) ∧
    ∀ δ : ℝ,0<δ → δ<1 → η=D/(G*sqrt (n*log (exp 1/δ))) →
      1-δ≤P.real {w | X w≤K*(D*G*min 1 (sqrt (log (exp 1/δ)/n)))}

theorem last_iterate_tuned {d : ℕ} (hd : 0<d) : ∃ K : ℝ,0<K ∧ TunedRates.{u,v} d K := by
  obtain ⟨C,hC,he,hp,_⟩ := last_iterate_complete.{u,v}
  let j := (d:ℝ)*sqrt d
  let A := 1+(d:ℝ)^2+j*(1+log d)
  let K := max 2 (2*C*A)
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hl := log_nonneg hd1
  have hj : 0≤j := by dsimp [j];positivity
  have hA : 1≤A := by dsimp [A];linarith only [sq_nonneg (d:ℝ),mul_nonneg hj (by linarith only [hl] : 0≤1+log d)]
  have hK : 2≤K := le_max_left ..
  have hKC : 2*C*A≤K := le_max_right ..
  refine ⟨K,by linarith only [hK],?_⟩
  intro Ω Z mΩ mZ n H μ hμ loss P hP G η D seed W z x₀ run p hD hG hH hc ha hdist hn X
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hsn := sqrt_pos.mpr hn'
  let c := D^2/(n*η)
  let b := η*G^2
  have consume {t q : ℝ} (hη : 0<η) (ht : 1≤t) (hq : q≤A*t) : C*(c+b*q)≤C*A*(c+b*t) := by
    have hc₀ : 0≤c := by dsimp [c];positivity
    have hb : 0≤b := by dsimp [b];positivity
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hb) hC.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hc₀) hC.le]
  constructor
  · intro hstep
    have hη := hstep ▸ div_pos hD (mul_pos hG hsn)
    have hs : c+b*1=2*(D*G/sqrt n) := by
      dsimp only [c,b];rw [hstep]
      simpa only [mul_one,sqrt_div zero_le_one,sqrt_one,mul_one_div] using
        Spectral.tuned_balance hn' zero_lt_one hD hG
    have hL : 1≤log (exp 1*d) := by rw [log_mul (exp_ne_zero _) hd'.ne',log_exp];linarith only [hl]
    have hq : dimPenalty d≤A*1 := (div_le_self (sq_nonneg (d:ℝ)) hL).trans (by
      dsimp only [A];linarith only [mul_nonneg hj (by linarith only [hl] : 0≤1+log d)])
    have h := (he run p hη hG hH hc ha hdist hd hn).trans (consume hη le_rfl hq)
    rw [hs] at h
    exact h.trans ((by ring : C*A*(2*(D*G/sqrt n))=(2*C*A)*(D*G/sqrt n)) ▸ mul_le_mul_of_nonneg_right hKC (by positivity))
  · intro δ hδ hδ' hstep
    let t := log (exp 1/δ)
    have ht : 1≤t := by dsimp [t];rw [log_div (exp_ne_zero _) hδ.ne',log_exp];linarith only [log_nonpos hδ.le hδ'.le]
    have ht' : 0<t := zero_lt_one.trans_le ht
    have hst := sqrt_pos.mpr (mul_pos hn' ht')
    have hη : 0<η := hstep ▸ div_pos hD (mul_pos hG hst)
    have hr : 0≤D*G := mul_nonneg hD.le hG.le
    by_cases hbig : (n:ℝ)≤t
    · have hs : (1:ℝ)≤sqrt (t/n) := le_sqrt_of_sq_le (by simpa only [one_pow] using (one_le_div hn').mpr hbig)
      change 1-δ≤P.real {w | X w≤K*(D*G*min 1 (sqrt (t/n)))}
      rw [min_eq_left hs,mul_one]
      have hnrt : (n:ℝ)≤sqrt (n*t) := le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left hbig hn'.le])
      have hbound : n*η*G^2≤D*G := by
        rw [show (n:ℝ)*η*G^2=D*G*(n/sqrt (n*t)) by rw [hstep];dsimp [t] at *;field_simp]
        exact mul_le_of_le_one_right hr ((div_le_one hst).mpr hnrt)
      have hh : {w | X w≤K*(D*G)} =ᵐ[P] univ := by
        filter_upwards [run.steps,run.initial] with w hw hw₀
        have h := hw.population_excess_cap p hη.le hG.le (fun _ _ ↦ (W _ w).2) hc ha (hw₀ ▸ hdist) le_rfl
        simp only [mem_univ,iff_true];exact h.trans (by linarith only [hbound,mul_le_mul_of_nonneg_right hK hr])
      rw [measureReal_congr hh,probReal_univ];linarith
    · have hsmall := (sqrt_le_one).mpr ((div_le_one hn').mpr (le_of_not_ge hbig))
      change 1-δ≤P.real {w | X w≤K*(D*G*min 1 (sqrt (t/n)))}
      rw [min_eq_right hsmall]
      have eq : log (exp 1*d/δ)=log d+t := by
        rw [←log_mul hd'.ne' (by positivity : exp 1/δ≠0)];congr 1;ring
      have hw : (d:ℝ)^2+j*log (exp 1*d/δ)≤A*t := by
        rw [eq];dsimp only [A]
        nlinarith only [ht,mul_le_mul_of_nonneg_left ht (sq_nonneg (d:ℝ)),mul_le_mul_of_nonneg_left ht (mul_nonneg hj hl)]
      have bal : c+b*t=2*(D*G*sqrt (t/n)) := by dsimp only [b,c];rw [hstep];exact Spectral.tuned_balance hn' ht' hD hG
      apply (hp run p hη hG hH hc ha hdist hd hn δ hδ hδ').2.trans
      refine measureReal_mono ?_ (measure_ne_top _ _);intro w hw'
      have hbound := consume hη ht hw
      rw [bal] at hbound
      change X w≤_ at hw'
      exact hw'.trans (hbound.trans (by linarith only [mul_le_mul_of_nonneg_right hKC (mul_nonneg hr (sqrt_nonneg (t/n)))]))
end LastIterate
