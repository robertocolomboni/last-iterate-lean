module
public import LastIterate.Panel.CommitWeights
public import LastIterate.Panel.CommitAngle
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! A single Borel map of the forecast and the two past lists. In
particular its definition never inspects the terminal iterate or event. -/
@[expose] public section
namespace LastIterate.Panel.Commit
open Set MeasureTheory NormedSpace
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k m : ℕ}
abbrev Data (E : Type*) (k m : ℕ) := E × (Fin k → E) × (Fin m → E)

def good : Set (Data E k m) :=
  {p | (0<m ∧ p.1 ∉ convexHull ℝ (range p.2.1)) ∧ p.1 ∉ convexHull ℝ (range p.2.2)}

theorem good_open : IsOpen (good (E:=E) (k:=k) (m:=m)) :=
  ((isOpen_const).inter (closed_hull_incidence.isOpen_compl.preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).inter
    (closed_hull_incidence.isOpen_compl.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

abbrev Good (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k m : ℕ) :=
  ↥(good (E:=E) (k:=k) (m:=m))

/-- On separated compact lists the real supremum used in score is an
attained maximum, just as in the displayed definition in the manuscript. -/
theorem score_is_maximum {U : Set E} {c : E} (w : E) (hc : c∉U)
    (hU : IsCompact U) (hne : U.Nonempty) : ∃ a∈U, angle c w a = score U c w := by
  have hd : Continuous (fun a : E ↦ c-a) := continuous_const.sub continuous_id
  have hne' (a : E) (ha : a∈U) : ‖c-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by
    intro hh; apply hc; rwa [hh]))
  have hn : ContinuousOn (fun a : E ↦ normalize (c-a)) U :=
    (hd.norm.continuousOn.inv₀ hne').smul hd.continuousOn
  have hf : ContinuousOn (angle c w) U := by
    intro a ha
    exact continuousWithinAt_const.max (continuousWithinAt_const.inner (𝕜:=ℝ) (hn a ha))
  obtain ⟨a,ha,hm⟩ := hU.exists_isMaxOn hne hf
  refine ⟨a,ha,le_antisymm (le_csSup (bounded_angles ..) (mem_image_of_mem _ ha)) ?_⟩
  apply csSup_le (hne.image _)
  rintro _ ⟨b,hb,rfl⟩; exact hm hb

theorem continuous_score : Continuous (fun p : Good E k m × Wt k ↦
    score (convexHull ℝ (range p.1.val.2.2)) p.1.val.1 (bary p.1.val.2.1 p.2)) := by
  let C (t : (Good E k m × Wt k) × Wt m) := t.1.1.val.1
  let V (t : (Good E k m × Wt k) × Wt m) := t.1.1.val.2.1
  let U (t : (Good E k m × Wt k) × Wt m) := t.1.1.val.2.2
  let W (t : (Good E k m × Wt k) × Wt m) := bary (V t) t.1.2
  let A (t : (Good E k m × Wt k) × Wt m) := bary (U t) t.2
  have hc : Continuous C := by unfold C; fun_prop
  have hv : Continuous V := by unfold V; fun_prop
  have hu : Continuous U := by unfold U; fun_prop
  have hw : Continuous W := continuous_bary.comp (hv.prodMk (continuous_snd.comp continuous_fst))
  have ha : Continuous A := continuous_bary.comp (hu.prodMk continuous_snd)
  have nW t : C t-W t≠0 := by
    apply sub_ne_zero.mpr; intro he; apply t.1.1.2.1.2
    change C t ∈ convexHull ℝ (range (V t)); rw [he]; exact bary_mem (V t) t.1.2
  have nA t : C t-A t≠0 := by
    apply sub_ne_zero.mpr; intro he; apply t.1.1.2.2
    change C t ∈ convexHull ℝ (range (U t)); rw [he]; exact bary_mem (U t) t.2
  have normed {f : (Good E k m × Wt k) × Wt m → E} (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
      Continuous (fun t ↦ normalize (f t)) :=
    (hf.norm.inv₀ (fun t ↦ norm_ne_zero_iff.mpr (hn t))).smul hf
  let f (p : Good E k m × Wt k) (r : Wt m) := angle p.1.val.1 (bary p.1.val.2.1 p.2) (bary p.1.val.2.2 r)
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun t ↦ max (0:ℝ) ⟪normalize (C t-W t), normalize (C t-A t)⟫)
    exact continuous_const.max ((normed (f:=fun t ↦ C t-W t) (hc.sub hw) nW).inner
      (𝕜:=ℝ) (normed (f:=fun t ↦ C t-A t) (hc.sub ha) nA))
  have hh := isCompact_univ.continuous_sSup (K := (univ : Set (Wt m))) (f:=f) hf
  convert hh using 1
  ext p
  simp [score,← bary_range,← range_comp,f,Function.comp_def]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem weights_choice (i₀ : Fin k) :
    ∃ γ : Data E k m → Wt k, Measurable γ ∧
      (∀ p ∈ good, ∀ w ∈ convexHull ℝ (range p.2.1),
        score (convexHull ℝ (range p.2.2)) p.1 (bary p.2.1 (γ p)) ≤
        score (convexHull ℝ (range p.2.2)) p.1 w) ∧
      ∀ p ∉ good, γ p = vertex i₀ := by
  classical
  let _ : Nonempty (Wt k) := ⟨vertex i₀⟩
  obtain ⟨g,hg,h⟩ := measurable_argmin _ (continuous_score (E:=E) (k:=k) (m:=m))
  let γ (p : Data E k m) := if hp : p∈good then g ⟨p,hp⟩ else vertex i₀
  refine ⟨γ,hg.dite (g := fun _ ↦ vertex i₀) measurable_const good_open.measurableSet,?_,?_⟩
  · intro p hp w hw
    rw [← bary_range] at hw
    obtain ⟨s,rfl⟩ := hw
    simpa [γ,hp] using h ⟨p,hp⟩ s
  · intro p hp; simp [γ,hp]

end LastIterate.Panel.Commit
