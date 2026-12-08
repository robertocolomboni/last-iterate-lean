module

public import LastIterate.Localization.MeanRoom

/-! The actual localization implication for the sharper expectation.
The normalized refined-mean theorem is separate, so this intermediate
implication does not claim the boxed main theorem by itself. -/

public section
namespace LastIterate
open Set Metric Real MeasureTheory Signs Normalization LastIterate.Localization
universe u v

@[expose] def InitialExpected (C : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η G D : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (_ : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (_ : PopulationLossOn H μ loss G)
    (_ : 0<η) (_ : 0<G) (_ : Convex ℝ H) (_ : IsClosed H)
    (_ : ∃ x∈H,IsMinOn (populationRisk μ loss) H x)
    (_ : infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D) (_ : 0<d) (_ : 0<n),
    ∫ w,excessRisk H μ loss (W n w) ∂P≤C*(D^2/(n*η)+η*G^2*((d:ℝ)^2/log (exp 1*d)))

@[expose] def BoundedExpected (C : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η G B : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H},
    FiniteSampleRun P μ H loss η G n x₀ seed W samples → PopulationLossOn H μ loss G →
    0<η → 0<G → 0<B → Convex ℝ H → IsClosed H → (∀ x∈H,∀ y∈H,‖x-y‖≤B) → 0<d → 0<n →
    (∫ w,excessRisk H μ loss (W n w) ∂P) ≤ C*(B^2/(n*η)+η*G^2*dimPenalty d)

theorem last_iterate_expected_of_bounded {C : ℝ} (hC : 0<C) (hbounded : BoundedExpected.{u,v} C) :
    ∃ K : ℝ,0<K ∧ InitialExpected.{u,v} K := by
  obtain ⟨C₂,hC₂,hsecond⟩ := last_iterate_second_moment.{u,v}
  refine ⟨8193*C+C₂,by positivity,?_⟩
  intro Ω Z mΩ mZ d n H μ hμ loss P hP η G D seed W z x₀ run p hη hG hH hc hatt hinit hd hn
  obtain ⟨u,hu,hD⟩ := p.exists_minimizer_dist_le hG.le hc hatt hinit
  let u' : H := ⟨u,hu.1⟩
  have hmin : IsMinOn (populationRisk μ loss) H u' := isMinOn_iff.mpr fun x hx ↦ by
    change populationRisk μ loss u≤_;rw [hu.2];exact sub_nonneg.mp (excessRisk_nonneg hx hatt)
  let a := 32*sqrt (log (exp 1*d))
  let r := 2*D+a*(η*G)*sqrt n
  let K := H∩closedBall (x₀:RowVector d) r
  let X := fun w ↦ excessRisk H μ loss (W n w)
  obtain ⟨ha,hr,he,hrb,hmb⟩ := localization_mean_room hd hn ((norm_nonneg _).trans hD) hη hG
  obtain ⟨hk,hv,hdiam,hum,hopt,pk,x',Y,_,rn,hy,hex⟩ := local_ball run p hH hc hn hη hG (a := a) ha u' hmin hD
  have hdiam' : ∀ x∈K,∀ y∈K,‖x-y‖≤2*r := fun x hx y hy ↦ by
    rw [← dist_eq_norm];exact (dist_le_diam_of_mem hk.isBounded hx hy).trans hdiam
  let T := fun w ↦ excessRisk K μ loss (Y n w)
  let I := inside K W n
  have ht (w) : T w=excessRisk H μ loss (Y n w) := by dsimp [T,excessRisk];rw [hopt]
  have ht₀ (w) : 0≤T w := ht w ▸ excessRisk_nonneg (Y n w).2.1 hatt
  have hx₀ (w) : 0≤X w := excessRisk_nonneg (W n w).2 hatt
  have hF : Measurable (fun x:H ↦ populationRisk μ loss x) := p.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hkF : Measurable (fun x:K ↦ populationRisk μ loss x) := pk.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hmX : Measurable X := (hF.comp ((run.adapted n le_rfl).mono (run.filtration.le _) le_rfl)).sub_const _
  have hmT : Measurable T := (hkF.comp ((rn.adapted n le_rfl).mono (rn.filtration.le _) le_rfl)).sub_const _
  have hTi : Integrable T P := Integrable.of_bound hmT.aestronglyMeasurable (G*(2*r)) (.of_forall fun w ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (ht₀ w),ht]
    unfold excessRisk
    rw [← hu.2]
    exact (le_abs_self _).trans ((p.abs_risk_sub_le (Y n w).2.1 hu.1).trans (mul_le_mul_of_nonneg_left
      (hdiam' _ (Y n w).2 _ hum) hG.le)))
  obtain ⟨hXi,hroot⟩ := hsecond run p hη hG hH hc hatt hinit hd hn
  have hX2 := (memLp_two_iff_integrable_sq hmX.aestronglyMeasurable).mpr hXi
  have htransfer := coupled_mean_cost hX2 hx₀ hTi ht₀ (run.filtration.le n _ (inside_measurable run hk.isClosed n le_rfl)) (fun w hw ↦ by
    rw [ht,show (Y n w:RowVector d)=W n w from hy _ _ hw])
  have htail : sqrt (P.real Iᶜ)≤1/(d:ℝ)^2 := (sqrt_le_sqrt (hex.trans he)).trans_eq (sqrt_sq (by positivity))
  have hcharge : sqrt (∫ w,(X w)^2 ∂P)*sqrt (P.real Iᶜ)≤C₂*(D^2/(n*η)+η*G^2*dimPenalty d) :=
    (mul_le_mul hroot htail (sqrt_nonneg _) (by positivity)).trans (by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left hmb hC₂.le)
  have hloc := (hbounded rn pk hη hG (show 0<2*r by positivity) hv hk.isClosed hdiam' hd hn).trans
    (mul_le_mul_of_nonneg_left hrb hC.le)
  change (∫ w, X w ∂P)≤(8193*C+C₂)*(D^2/(n*η)+η*G^2*dimPenalty d)
  exact htransfer.trans ((add_le_add hloc hcharge).trans_eq (by ring))

theorem last_iterate_expected_of_normalized {C : ℝ} (hC : 0<C) (hbounded : NormalizedMeanRate.{u,v} dimPenalty C) :
    ∃ K : ℝ,0<K ∧ InitialExpected.{u,v} K :=
  last_iterate_expected_of_bounded hC (fun r p hη hG hB hH hc hdiam hd hn ↦
    mean_to_original hbounded r p hη hG hB hH hc hdiam hd hn)

end LastIterate

