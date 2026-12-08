module

public import LastIterate.Localization.SquareTail

/-! The true second-moment estimate needed to charge the original
trajectory on the exceptional exit event in the refined mean proof. -/

public section
namespace LastIterate
open Set Real MeasureTheory Signs LastIterate.Localization
universe u v

@[expose] def InitialSecondMoment (C : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η G D : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (_ : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (_ : PopulationLossOn H μ loss G)
    (_ : 0<η) (_ : 0<G) (_ : Convex ℝ H) (_ : IsClosed H)
    (_ : ∃ x∈H,IsMinOn (populationRisk μ loss) H x)
    (_ : Metric.infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D)
    (_ : 0<d) (_ : 0<n),
    let X (w) := excessRisk H μ loss (W n w)
    Integrable (fun w ↦ (X w)^2) P ∧ sqrt (∫ w,(X w)^2 ∂P)≤C*(D^2/(n*η)+(d:ℝ)^2*η*G^2)

theorem last_iterate_second_moment : ∃ C : ℝ,0<C ∧ InitialSecondMoment.{u,v} C := by
  obtain ⟨C,hC,hp⟩ := last_iterate_confidence.{u,v}
  refine ⟨sqrt (2*(1+25*(π/2)))*(5*C),by positivity,?_⟩
  intro Ω Z mΩ mZ d n H μ _ loss P _ η G D seed W samples x₀ run p hη hG hH hc hatt hinit hd hn X
  let B := 5*C*(D^2/(n*η)+(d:ℝ)^2*η*G^2)
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hB : 0<B := by dsimp only [B];positivity
  have hF : Measurable (fun x:H ↦ populationRisk μ loss x) := p.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable X := (hF.comp ((run.adapted n le_rfl).mono (run.filtration.le _) le_rfl)).sub_const _
  have hcap : ∀ᵐ w ∂P, X w≤D*G+n*η*G^2 := by
    filter_upwards [run.steps,run.initial] with w hw hin
    exact hw.population_excess_cap p hη.le hG.le (fun i _ ↦ (W i w).2) hc hatt (hin ▸ hinit) le_rfl
  have htail t (ht : 0<t) : P.real {w | B*(1+t)<X w}≤exp (-t) := by
    have hz := (hp run p hη hG hH hc hatt hinit hd hn (exp (-t)) (exp_pos _) (by simpa using exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).1
    have hh : log (exp 1*d/exp (-t))=1+log d+t := by
      rw [log_div (by positivity) (exp_pos _).ne',log_mul (exp_pos _).ne' hd₀.ne',log_exp,log_exp]
      ring
    rw [hh] at hz
    have hlog : log (d:ℝ)≤2*sqrt d := by
      have h := log_le_rpow_div hd₀.le (by norm_num : (0:ℝ)<1/2)
      rw [← sqrt_eq_rpow] at h
      linarith only [h]
    have hr₁ : 1≤sqrt (d:ℝ) := by simpa using sqrt_le_sqrt hd₁
    have hr : sqrt (d:ℝ)≤d := by nlinarith only [sq_sqrt hd₀.le,mul_nonneg (sqrt_nonneg (d:ℝ)) (sub_nonneg.mpr hr₁)]
    have hs := mul_le_mul_of_nonneg_left hr hd₀.le
    have hlog' := mul_le_mul_of_nonneg_left hlog (show 0≤(d:ℝ)*sqrt d by positivity)
    have hdd := congrArg ((d:ℝ)*·) (sq_sqrt hd₀.le)
    have hj : (d:ℝ)^2+d*sqrt d*(1+log d+t)≤(d:ℝ)^2*(4+t) := by
      nlinarith only [hs,hlog',hdd,mul_le_mul_of_nonneg_right hs ht.le]
    refine (measureReal_mono ?_).trans hz
    intro w hw
    apply lt_of_le_of_lt _ (show B*(1+t)<X w from hw)
    dsimp only [B]
    have hcj := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (show 0≤η*G^2 by positivity)) hC.le
    have HA : 0≤C*(D^2/(n*η)) := by positivity
    have HD : 0≤C*((d:ℝ)^2*η*G^2) := by positivity
    linarith only [hcj,HA,HD,mul_nonneg HA ht.le,mul_nonneg HD ht.le]
  obtain ⟨hi,hb⟩ := square_tail hm (fun w ↦ excessRisk_nonneg (W n w).2 hatt) hB hcap htail
  exact ⟨hi,hb.trans_eq (by dsimp only [B];ring)⟩

end LastIterate

