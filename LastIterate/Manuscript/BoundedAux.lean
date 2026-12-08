module
public import LastIterate.Main

/-! Both conclusions of the newly boxed bounded-domain lemma, with the
same constant. Keep the manuscript's general RowVector measurable instance
and universes, before importing the small-universe worst-case models. -/
public section
namespace LastIterate.Manuscript
open Set MeasureTheory Real Signs LastIterate.Localization
universe u v

theorem aux_bounded :
    ∃ C : ℝ,0<C ∧
      ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
        {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ]
        {loss : RowVector d→Z→ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
        {η G B : ℝ} {seed : InitialInformation Ω} {W : ℕ→Ω→H}
        {samples : ℕ→Ω→Z} {x₀ : H},
      FiniteSampleRun P μ H loss η G n x₀ seed W samples → PopulationLossOn H μ loss G →
      0<η → 0<G → 0<B → Convex ℝ H → IsClosed H →
      (∀ x∈H,∀ y∈H,‖x-y‖≤B) → 0<d → 0<n →
      ((∫ w,excessRisk H μ loss (W n w) ∂P)≤C*(B^2/(n*η)+η*G^2*dimPenalty d)) ∧
      ∀ δ : ℝ,0<δ → δ<1 → P.real
        {w | C*(B^2/(n*η)+η*G^2*((d:ℝ)^2+(d:ℝ)*sqrt d*log (exp 1*d/δ)))<
          excessRisk H μ loss (W n w)}≤δ := by
  obtain ⟨C₁,hC₁,hmean⟩ := bounded_expected.{u,v}
  obtain ⟨C₂,hC₂,htail⟩ := bounded_domain_cross_pac.{u,v}
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left ..),?_⟩
  intro Ω Z mΩ mZ d n H μ hμ loss P hP η G B seed W samples x₀ run p hη hG hB hH hc hdia hd hn
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hlog : 0≤log (exp 1*d) := by
    rw [log_mul (exp_ne_zero _) hd₀.ne',log_exp]
    linarith only [log_nonneg (Nat.one_le_cast.mpr hd : (1:ℝ)≤d)]
  have hdim : 0≤dimPenalty d := div_nonneg (sq_nonneg _) hlog
  refine ⟨(hmean run p hη hG hB hH hc hdia hd hn).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),?_⟩
  intro δ hδ hδ'
  have hq : 1≤exp 1*(d:ℝ)/δ := by
    apply (le_div_iff₀ hδ).mpr
    have h1 : 1≤exp (1:ℝ) := by
      simpa only [exp_zero] using (exp_le_exp.mpr (by norm_num : (0:ℝ)≤1))
    nlinarith only [mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hd : (1:ℝ)≤d)
      (show 0≤exp 1 by positivity),h1,hδ']
  have hld := log_nonneg hq
  have hnon : 0≤B^2/(n*η)+η*G^2*((d:ℝ)^2+(d:ℝ)*sqrt d*log (exp 1*d/δ)) := by positivity
  have hp := (htail run p hη hG hB hH hc hdia hd hn).1 δ hδ hδ'
  exact (measureReal_mono (fun w hw ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right ..) hnon) hw)).trans hp

/-- The new appendix guide explicitly localizes first and integrates the
unbounded-domain tail second. This proof follows that order. -/
theorem integrated_unbounded_pac : ∃ C : ℝ,0<C ∧
    ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
      {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ]
      {loss : RowVector d→Z→ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
      {η G D : ℝ} {seed : InitialInformation Ω} {W : ℕ→Ω→H}
      {samples : ℕ→Ω→Z} {x₀ : H},
    FiniteSampleRun P μ H loss η G n x₀ seed W samples → PopulationLossOn H μ loss G →
    0<η → 0<G → Convex ℝ H → IsClosed H →
    (∃ x∈H,IsMinOn (populationRisk μ loss) H x) →
    Metric.infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D → 0<d → 0<n →
    (∫ w,excessRisk H μ loss (W n w) ∂P)≤C*(D^2/(n*η)+η*G^2*(d:ℝ)^2) := by
  obtain ⟨C,hC,hP⟩ := last_iterate_confidence.{u,v}
  refine ⟨5*C,by positivity,?_⟩
  intro Ω Z mΩ mZ d n H μ hμ loss P hprob η G D seed W samples x₀ run p hη hG hH hc hat hD hd hn
  let f := fun w ↦ excessRisk H μ loss (W n w)
  let b := η*G^2
  have hb : 0<b := by dsimp [b];positivity
  have hmeas : Measurable f :=
    ((p.lipschitzOnWith hG.le).continuousOn.domRestrict.measurable.comp
      ((run.adapted n le_rfl).mono (run.filtration.le n) le_rfl)).sub measurable_const
  have hbound : ∀ᵐ w ∂P,0≤f w ∧ f w≤D*G+n*η*G^2 := by
    filter_upwards [run.initial,run.steps] with w hinit hsteps
    exact ⟨excessRisk_nonneg (W n w).2 hat,
      hsteps.population_excess_cap p hη.le hG.le (fun i _ ↦ (W i w).2)
        hc hat (by rw [hinit];exact hD) le_rfl⟩
  have hi : Integrable f P := by
    apply (integrable_const (D*G+n*η*G^2)).mono' hmeas.aestronglyMeasurable
    filter_upwards [hbound] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
    exact hw.2
  let A := D/(η*G*sqrt (n:ℝ))
  have hn₀ : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hA : b*A^2=D^2/(n*η) := by
    dsimp [b,A]
    rw [div_pow,mul_pow,mul_pow,sq_sqrt hn₀.le]
    field_simp
  have ht (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1) :
      P.real {w | C*(A^2+(d:ℝ)^2+(d:ℝ)*sqrt d*log (exp 1*d/δ))<f w/b}≤δ := by
    have hp := (hP run p hη hG hH hc hat hD hd hn δ hδ hδ').1
    refine (measureReal_mono ?_).trans hp
    intro w hw
    have hw' := (lt_div_iff₀ hb).mp hw
    change C*(D^2/(n*η)+b*((d:ℝ)^2+(d:ℝ)*sqrt d*log (exp 1*d/δ)))<f w
    have he : C*(D^2/(n*η)+b*((d:ℝ)^2+(d:ℝ)*sqrt d*log (exp 1*d/δ)))=
        C*(A^2+(d:ℝ)^2+(d:ℝ)*sqrt d*log (exp 1*d/δ))*b := by
      rw [←hA];ring
    rwa [he]
  have h := Cross.mean_of_cross_confidence (hi.div_const b) hC hd ht
  rw [integral_div] at h
  have h' := (div_le_iff₀ hb).mp h
  calc
    _ ≤ (5*C*(A^2+(d:ℝ)^2))*b := h'
    _ = _ := by rw [←hA];dsimp [b];ring

end LastIterate.Manuscript
