module

public import LastIterate.Levels.VisitWitness

/-! Measurability of the existential witness search BEFORE observing the
tracking error to be charged. Compact projections, no measurable selection. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ}

omit [ProperSpace E] in
theorem ProxObjective.closed_relative_support_graph (o : ProxObjective H F) :
    IsClosed {p : H × E | RelativeSupport H F p.1 p.2} := by
  obtain ⟨_,hl⟩ := o.lipschitz
  have hf : Continuous (fun x : H ↦ F x) := continuousOn_iff_continuous_domRestrict.mp hl.continuousOn
  have he : {p : H × E | RelativeSupport H F p.1 p.2} =
      ⋂ v : H, {p : H × E | F p.1 + ⟪p.2,(v:E)-p.1⟫ ≤ F v} := by
    ext p;simp only [mem_ofPred_eq,mem_iInter,RelativeSupport,Subtype.forall]
  rw [he]
  exact isClosed_iInter fun v ↦ isClosed_le ((hf.comp continuous_fst).add
    (continuous_snd.inner (𝕜 := ℝ) (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))) continuous_const

theorem ProxObjective.witnessPossibility_closed (o : ProxObjective H F)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (Fstar η level z u : ℝ) (j a : ℕ) :
    IsClosed (witnessPossibility H F Fstar η level z u j a) := by
  obtain ⟨x,hx⟩ := o.nonempty
  have hbounded : Bornology.IsBounded H := Metric.isBounded_closedBall.subset
    (show H ⊆ Metric.closedBall x 2 from fun y hy ↦ by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hdiam y hy x hx)
  let : CompactSpace H := isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded o.closed hbounded)
  let G := Metric.closedBall (0:E) (624*(2*u)/sqrt j)
  let : CompactSpace G := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) _)
  let S := H × H × G
  let v := fun t : E × S ↦ t.1
  let q := fun t : E × S ↦ t.2.1
  let y := fun t : E × S ↦ t.2.2.1
  let g := fun t : E × S ↦ (t.2.2.2:E)
  have hv : Continuous v := continuous_fst
  have hq : Continuous q := continuous_fst.comp continuous_snd
  have hy : Continuous y := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hg : Continuous g := continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hq' := continuous_subtype_val.comp hq
  have hy' := continuous_subtype_val.comp hy
  obtain ⟨_,hl⟩ := o.lipschitz
  have hf : Continuous (fun x : H ↦ F x) := continuousOn_iff_continuous_domRestrict.mp hl.continuousOn
  let r := 160*u*32^a*η*sqrt j
  let A := {t : E × S | RelativeSupport H F (y t) (g t) ∧ z/sqrt j≤‖g t‖ ∧
    ‖(q t:E)-y t‖≤78*η*sqrt j*(2*u) ∧ (F (q t)-Fstar)/η∈Icc level (level+2) ∧
    z^2/8≤(F (y t)-F (q t))/η ∧ (F (y t)-F (q t))/η≤48672*(2*u)^2 ∧
    ‖(q t:E)-v t‖≤r ∧ ‖(y t:E)-v t‖≤r}
  have hA : IsClosed A := by
    have hsup := o.closed_relative_support_graph.preimage (hy.prodMk hg)
    have h1 := isClosed_le (continuous_const (y := z/sqrt j)) hg.norm
    have h2 := isClosed_le (hq'.sub hy').norm (continuous_const (y := 78*η*sqrt j*(2*u)))
    have h3 := isClosed_Icc (a := level) (b := level+2) |>.preimage
      (((hf.comp hq).sub (continuous_const (y := Fstar))).div_const η)
    have hd := ((hf.comp hy).sub (hf.comp hq)).div_const η
    have h4 := isClosed_le (continuous_const (y := z^2/8)) hd
    have h5 := isClosed_le hd (continuous_const (y := 48672*(2*u)^2))
    have h6 := isClosed_le (hq'.sub hv).norm (continuous_const (y := r))
    have h7 := isClosed_le (hy'.sub hv).norm (continuous_const (y := r))
    exact hsup.inter (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7))))))
  have he : witnessPossibility H F Fstar η level z u j a=Prod.fst '' A := by
    ext b
    constructor
    · rintro ⟨Q,Y,g',hw,hQ,hY⟩
      have hgn : g'∈G := by simpa only [G,Metric.mem_closedBall,dist_zero_right] using hw.norm_upper
      exact ⟨(b,⟨Q,hw.q_mem⟩,⟨Y,hw.y_mem⟩,⟨g',hgn⟩),⟨hw.support,hw.norm_lower,hw.separation,
        hw.forecast_level,hw.drop_lower,hw.drop_upper,hQ,hY⟩,rfl⟩
    · rintro ⟨⟨b,Q,Y,g'⟩,hh,rfl⟩
      obtain ⟨hs,hn,hsep,hl,hlo,hhi,hQ,hY⟩ := hh
      exact ⟨Q,Y,g',⟨Q.2,Y.2,hs,hn,by simpa only [G,Metric.mem_closedBall,dist_zero_right] using g'.2,
        hsep,hl,hlo,hhi⟩,hQ,hY⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace A hA

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {sample : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.witness_event_adapted
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W sample)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    (j a : ℕ) (level z u : ℝ) :
    MeasurableSet[run.filtration (n-steepLag j a)]
      (scaleForecast o hη W n j a ⁻¹' witnessPossibility H (populationRisk μ loss) (optimalRisk H μ loss)
        η level z u j a) := by
  have hf := measurable_subtype_coe.comp ((o.feasibleOrbit_measurable hη (steepLag j a)).comp
    (run.adapted (n-steepLag j a) (Nat.sub_le ..)))
  exact hf (o.witnessPossibility_closed hdiam _ _ _ _ _ _ _).measurableSet

end LastIterate
