module
public import LastIterate.Applications.ClassicalRuns
public import LastIterate.Panel.Selection
public import LastIterate.Forecast.Support
import all LastIterate.Lower.PublicProx

/-! A law-blind jointly measurable slope selector, including at the
relative boundary of unbounded H, on a completely arbitrary observation
space. Code the countably many support inequalities in a Polish test
space, where projecting over the closed slope ball preserves closedness. -/
@[expose] public section
namespace LastIterate.ClassicalSteps
open Set MeasureTheory Metric TopologicalSpace WorstCase PublicProx
open scoped RealInnerProductSpace
variable {d : ℕ} {G : ℝ}
theorem public_slope (p : PublicInput d) (hG : 0≤G) (h : Good p G) :
    ∃ g : p.H × p.samples.carrier → Ambient d,Measurable g ∧ ∀ q, ‖g q‖≤G ∧
      RelativeSupport p.H (extend p q.2) q.1 (g q) := by
  let _ : Nonempty p.H := ⟨p.start⟩
  let B := closedBall (0:Ambient d) G
  let _ : Nonempty B := ⟨⟨0,mem_closedBall_self hG⟩⟩
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a := denseSeq p.H
  let X := p.H × (ℕ → ℝ)
  let code (q : p.H × p.samples.carrier) : X := (q.1, fun i ↦ p.loss (a i) q.2-p.loss q.1 q.2)
  have hm : Measurable code := measurable_fst.prodMk (Measurable.of_eval (fun i ↦
    (h.measurable.comp ((measurable_const (a:=a i)).prodMk measurable_snd)).sub h.measurable))
  let F (x : X) : Set B := {g | ∀ i, ⟪(g:Ambient d),(a i:Ambient d)-(x.1:Ambient d)⟫≤x.2 i}
  have hclosed : IsClosed {s : X × B | s.2 ∈ F s.1} := by
    rw [show {s : X × B | s.2 ∈ F s.1}=⋂ i : ℕ,{s : X × B | ⟪(s.2:Ambient d),(a i:Ambient d)-(s.1.1:Ambient d)⟫≤s.1.2 i} by
      ext s; simp [F]]
    apply isClosed_iInter; intro i
    exact isClosed_le ((continuous_subtype_val.comp continuous_snd).inner
      (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))
      ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  have he (q : p.H × p.samples.carrier) (g : B) : g∈F (code q) ↔
      RelativeSupport p.H (extend p q.2) q.1 (g:Ambient d) := by
    constructor
    · intro hg v hv
      let S : Set p.H := {v | extend p q.2 q.1+⟪(g:Ambient d),(v:Ambient d)-(q.1:Ambient d)⟫≤extend p q.2 v}
      have hs : IsClosed S := isClosed_le (continuous_const.add (continuous_const.inner
        (continuous_subtype_val.sub continuous_const))) (h.lip q.2).continuousOn.domRestrict
      apply (show (⟨v,hv⟩:p.H)∈S from ?_)
      apply closure_minimal (t:=S) _ hs ((denseRange_denseSeq p.H) ⟨v,hv⟩)
      rintro _ ⟨i,rfl⟩
      change extend p q.2 q.1+_≤extend p q.2 (a i)
      rw [extend_on,extend_on]
      exact (le_sub_iff_add_le').mp (hg i)
    · intro hg i
      have hh := hg (a i) (a i).2
      rw [extend_on,extend_on] at hh
      exact (le_sub_iff_add_le').mpr hh
  have hn (q : p.H × p.samples.carrier) : (F (code q)).Nonempty := by
    let o : ProxObjective p.H (extend p q.2) := ⟨⟨p.start,p.start.2⟩,h.closed,h.conv q.2,⟨_,h.lip q.2⟩⟩
    obtain ⟨g,hg,hn⟩ := o.exists_support_of_lipschitz (h.lip q.2) q.1.2
    have hn' : g∈B := by simpa only [B,mem_closedBall,dist_zero_right,Real.coe_toNNReal G hG] using hn
    exact ⟨⟨g,hn'⟩,(he q _).mpr hg⟩
  obtain ⟨s,hs,hf⟩ := Panel.selector_of_closed_hits (fun q ↦ F (code q)) hn
    (fun q ↦ hclosed.preimage (continuous_const.prodMk continuous_id))
    (fun C hc ↦ (Panel.closed_hits_of_compact_graph F hclosed C hc).preimage hm)
  exact ⟨fun q ↦ (s q:Ambient d),measurable_subtype_coe.comp hs,fun q ↦
    ⟨by simpa only [B,mem_closedBall,dist_zero_right] using (s q).2,(he q _).mp (hf q)⟩⟩
end LastIterate.ClassicalSteps
