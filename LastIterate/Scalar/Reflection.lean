module
public import LastIterate.Scalar.MomentLoss

/-! Applying the same comparison argument to the reflected sample
loss on [-b,-a] uses the same draws and the same random Lipschitz bound. -/
@[expose] public section
namespace LastIterate.Scalar
open Set MeasureTheory
variable {a b η : ℝ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {loss : ℝ → Z → ℝ} {L : Z → ℝ}

def flip (x : Ivl a b) : Ivl (-b) (-a) := ⟨-x.1,neg_le_neg x.2.2,neg_le_neg x.2.1⟩
def unflip (x : Ivl (-b) (-a)) : Ivl a b := ⟨-x.1,by linarith [x.2.2],by linarith [x.2.1]⟩

theorem flip_meas : Measurable (flip (a:=a) (b:=b)) :=
  measurable_subtype_coe.neg.subtype_mk
theorem unflip_meas : Measurable (unflip (a:=a) (b:=b)) :=
  measurable_subtype_coe.neg.subtype_mk

def mirror (loss : ℝ → Z → ℝ) (x : ℝ) := loss (-x)

theorem mirror_risk (x : ℝ) : populationRisk μ (mirror loss) x = populationRisk μ loss (-x) := rfl

theorem mirror_min {p : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p) :
    IsMinOn (populationRisk μ (mirror loss)) (Icc (-b) (-a)) (flip p) := by
  apply isMinOn_iff.mpr; intro x hx
  simpa only [mirror_risk,flip,neg_neg] using isMinOn_iff.mp hp (-x) (unflip (⟨x,hx⟩ : Ivl (-b) (-a))).2

namespace MomentLoss
variable (l : MomentLoss a b μ loss L)
include l

theorem reflected : MomentLoss (-b) (-a) μ (mirror loss) L := by
  refine ⟨l.joint.comp ((unflip_meas.comp measurable_fst).prodMk measurable_snd),?_,?_,l.nonneg,l.measurable,l.second,?_⟩
  · intro z; refine ⟨convex_Icc ..,?_⟩
    intro x hx y hy s t hs ht hst
    have h := (l.convex z).2 (unflip ⟨x,hx⟩).2 (unflip ⟨y,hy⟩).2 hs ht hst
    simpa only [unflip,mirror,smul_neg,neg_add_rev,add_comm] using h
  · intro z; apply lipschitzOnWith_iff_dist_le_mul.mpr; intro x hx y hy
    simpa only [unflip,mirror,dist_neg_neg] using (l.lip z).dist_le_mul _ (unflip ⟨x,hx⟩).2 _ (unflip ⟨y,hy⟩).2
  · obtain ⟨x,hx,hi⟩ := l.anchor
    exact ⟨-x,(flip (⟨x,hx⟩ : Ivl a b)).2,by simpa only [mirror,neg_neg] using hi⟩

theorem mirror_allowed (z : Z) (x y : Ivl a b)
    (h : Allowed η (η*L z) (slice (l.lip z).continuousOn) x y) :
    Allowed η (η*L z) (slice (l.reflected.lip z).continuousOn) (flip x) (flip y) := by
  intro u
  have hh := h (unflip u)
  change 2*η*(loss x z-loss (-(u:ℝ)) z) ≤ ((x:ℝ)- -u.1)^2-((y:ℝ)- -u.1)^2+(η*L z)^2 at hh
  change 2*η*(loss (- -(x:ℝ)) z-loss (-u.1) z) ≤ (-(x:ℝ)-u.1)^2-(-(y:ℝ)-u.1)^2+(η*L z)^2
  rw [neg_neg]; linarith only [hh]

end MomentLoss
end LastIterate.Scalar
