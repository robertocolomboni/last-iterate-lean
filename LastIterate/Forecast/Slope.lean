module

public import LastIterate.Forecast.VariationStopped

/-! Borel measurability of the *minimal* relative support slope including
on the boundary of an arbitrary nonempty closed convex domain. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ}

/-- Compact proper fibers allow projection of the closed relative-support
graph intersected with the closed ball of radius t. -/
theorem ProxObjective.isClosed_slope_sublevel (o : ProxObjective H F) (t : ℝ) :
    IsClosed {x : H | supportSlope H F x ≤ t} := by
  let Y := Metric.closedBall (0:E) t
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) t)
  let A := {q : H × Y | RelativeSupport H F q.1 q.2}
  obtain ⟨_,hl⟩ := o.lipschitz
  have hF : Continuous (fun x : H ↦ F x) := continuousOn_iff_continuous_domRestrict.mp hl.continuousOn
  have hA : IsClosed A := by
    have he : A = ⋂ v : H, {q : H × Y | F q.1+⟪(q.2:E),(v:E)-q.1⟫ ≤ F v} := by
      ext q
      simp only [A,mem_ofPred_eq,mem_iInter,RelativeSupport,Subtype.forall]
    rw [he]
    apply isClosed_iInter
    intro v
    exact isClosed_le ((hF.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).inner (𝕜 := ℝ)
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))) continuous_const
  have he : {x : H | supportSlope H F x ≤ t} = Prod.fst '' A := by
    ext x
    constructor
    · intro hx
      obtain ⟨g,hg,hn⟩ := o.exists_minimal_support x.2
      have hgn : ‖g‖ ≤ t := hn ▸ hx
      exact ⟨(x,⟨g,by simpa [Y] using hgn⟩),hg,rfl⟩
    · rintro ⟨⟨x,g⟩,hq,rfl⟩
      have hg : RelativeSupport H F x g := hq
      exact hg.slope_le.trans (by simpa only [Y,Metric.mem_closedBall,dist_zero_right] using g.2)
  rw [he]
  exact isClosedMap_fst_of_compactSpace A hA

theorem ProxObjective.slope_lowerSemicontinuous (o : ProxObjective H F) :
    LowerSemicontinuous (fun x : H ↦ supportSlope H F x) := by
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro t
  change IsOpen {x : H | t < supportSlope H F x}
  simpa only [← isOpen_compl_iff,Set.compl_ofPred,not_le] using o.isClosed_slope_sublevel t

theorem ProxObjective.slope_measurable [MeasurableSpace E] [BorelSpace E] (o : ProxObjective H F) :
    Measurable (fun x : H ↦ supportSlope H F x) :=
  measurable_of_Iic (fun t ↦ (o.isClosed_slope_sublevel t).measurableSet)

theorem ProxObjective.slope_le_lipschitz (o : ProxObjective H F) {G : NNReal}
    (hl : LipschitzOnWith G F H) (x : H) : supportSlope H F x ≤ G := by
  obtain ⟨g,hg,hgn⟩ := o.exists_support_of_lipschitz hl x.2
  exact hg.slope_le.trans hgn

end LastIterate
