module

public import LastIterate.Localization.PACRoom

/-! Initial-distance confidence bound for the last iterate (main:pac).
This is the confidence clause only, with no boundedness assumption on H. -/

public section
namespace LastIterate
open Set Metric MeasureTheory Real Signs Normalization LastIterate.Localization
universe u v

@[expose] def InitialConfidence (C : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η G D : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (_ : FiniteSampleRun P μ H loss η G n x₀ seed W samples) (_ : PopulationLossOn H μ loss G)
    (_ : 0<η) (_ : 0<G) (_ : Convex ℝ H) (_ : IsClosed H)
    (_ : ∃ x∈H,IsMinOn (populationRisk μ loss) H x)
    (_ : infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D)
    (_ : 0<d) (_ : 0<n), ∀ δ : ℝ,0<δ → δ<1 →
    let U := C*(D^2/(n*η)+η*G^2*((d:ℝ)^2+((d:ℝ)*sqrt d)*log (exp 1*d/δ)))
    P.real {w | U<excessRisk H μ loss (W n w)}≤δ ∧
      1-δ≤P.real {w | excessRisk H μ loss (W n w)≤U}

theorem last_iterate_confidence : ∃ C : ℝ,0<C ∧ InitialConfidence.{u,v} C := by
  obtain ⟨C,hC,hbp⟩ := bounded_domain_cross_pac.{u,v}
  refine ⟨2050*C,by positivity,?_⟩
  intro Ω Z mΩ mZ d n H μ _ loss P _ η G D seed W samples x₀ run p hη hG hH hc hatt hinit hd hn δ hδ hδ' U
  obtain ⟨u,hu,hD⟩ := p.exists_minimizer_dist_le hG.le hc hatt hinit
  let u' : H := ⟨u,hu.1⟩
  have hmin : IsMinOn (populationRisk μ loss) H u' := isMinOn_iff.mpr fun x hx ↦ by
    change populationRisk μ loss u≤_
    rw [hu.2]
    exact sub_nonneg.mp (excessRisk_nonneg hx hatt)
  let a := 16*sqrt (log (exp 1/δ))
  let r := 2*D+a*(η*G)*sqrt n
  obtain ⟨ha,hr,he,hroom⟩ := localization_confidence_room hd hn hδ hδ' hη hG ((norm_nonneg _).trans hD)
  let K := H∩closedBall (x₀:RowVector d) r
  obtain ⟨hK,hv,hdiam,_,hopt,pk,x',Y,_,yRun,hy,hex⟩ := local_ball run p hH hc hn hη hG (a := a) ha u' hmin hD
  have hdiam' : ∀ x∈K,∀ y∈K,‖x-y‖≤2*r := fun x hx y hy ↦ by
    rw [← dist_eq_norm];exact (dist_le_diam_of_mem hK.isBounded hx hy).trans hdiam
  have hδ₂ : δ/2<1 := by linarith
  have hbad := (hbp yRun pk hη hG (show 0<2*r by positivity) hv hK.isClosed hdiam' hd hn).1 (δ/2) (half_pos hδ) hδ₂
  let A := {w | U<excessRisk H μ loss (W n w)}
  let B := {w | C*((2*r)^2/(n*η)+η*G^2*((d:ℝ)^2+d*sqrt d*log (exp 1*d/(δ/2))))<excessRisk K μ loss (Y n w)}
  have hsub : A⊆(inside K W n)ᶜ ∪ B := by
    intro w hw
    by_cases hi : w∈inside K W n
    · apply Or.inr
      have hv : excessRisk K μ loss (Y n w)=excessRisk H μ loss (W n w) := by
        unfold excessRisk;rw [show (Y n w:RowVector d)=W n w from hy _ _ hi,hopt]
      change C*_ < excessRisk K μ loss (Y n w)
      rw [hv]
      apply lt_of_le_of_lt _ (show U<excessRisk H μ loss (W n w) from hw)
      simpa only [U,r,a,mul_left_comm,mul_assoc,mul_comm] using mul_le_mul_of_nonneg_left hroom hC.le
    · exact Or.inl hi
  have hsum : P.real A≤δ := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by change _+P.real B≤δ; linarith only [hex,he,show P.real B≤δ/2 from hbad]))
  refine ⟨hsum,?_⟩
  have hF : Measurable (fun x:H ↦ populationRisk μ loss x) := p.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((hF.comp ((run.adapted n le_rfl).mono (run.filtration.le _) le_rfl)).sub_const _)
  have heq : {w | excessRisk H μ loss (W n w)≤U}=Aᶜ := by
    ext w
    change excessRisk H μ loss (W n w)≤U ↔ ¬ U<excessRisk H μ loss (W n w)
    exact not_lt.symm
  rw [heq,probReal_compl_eq_one_sub hA]
  linarith only [hsum]

end LastIterate

