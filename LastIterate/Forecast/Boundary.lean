module
public import LastIterate.Forecast.Slope
public import LastIterate.Panel.Extension
/-! The unit-Lipschitz support at a feasible boundary point obtained by
restricting an ambient support of the *specific* infimal extension. -/
@[expose] public section
namespace LastIterate.Panel
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {H : Set E} {F : E → ℝ}
theorem boundary_support (o : ProxObjective H F) (hl : LipschitzOnWith 1 F H) :
    let U := extendUnit H (fun w : H ↦ F w)
    LipschitzWith 1 U ∧ ConvexOn ℝ univ U ∧ (∀ x : H,U x=F x) ∧
    (∀ x : H,∃ g : E,RelativeSupport univ U x g ∧ RelativeSupport H F x g ∧ ‖g‖≤1) ∧
    (∀ x : H,supportSlope H F x≤1) ∧ LowerSemicontinuous (fun x : H ↦ supportSlope H F x) := by
  let : Nonempty H := o.nonempty.to_subtype
  intro U
  have hL : LipschitzWith 1 (fun w : H ↦ F w) := hl.to_restrict
  have hu : LipschitzWith 1 U := extend_lipschitz hL
  have hc := extend_convex o.convex hL
  have ha (x : H) : U x=F x := extend_agrees hL x
  let u : ProxObjective univ U := ⟨univ_nonempty,isClosed_univ,hc,⟨1,hu.lipschitzOnWith⟩⟩
  have hs (x : H) : ∃ g : E,RelativeSupport univ U x g ∧ RelativeSupport H F x g ∧ ‖g‖≤1 := by
    obtain ⟨g,hg,hgn⟩ := u.exists_support_of_lipschitz hu.lipschitzOnWith (mem_univ (x:E))
    refine ⟨g,hg,fun y hy ↦ ?_,hgn⟩
    have hh := hg y (mem_univ y)
    rw [ha x,ha ⟨y,hy⟩] at hh;exact hh
  refine ⟨hu,hc,ha,hs,fun x ↦ ?_,o.slope_lowerSemicontinuous⟩
  obtain ⟨_,_,hg,hn⟩ := hs x
  exact hg.slope_le.trans hn
end LastIterate.Panel
