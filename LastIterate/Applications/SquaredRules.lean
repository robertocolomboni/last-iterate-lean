module
public import LastIterate.Applications.SquaredData

/-! Law-independent projected-gradient and rank-one-metric proximal rules
for the actual bounded regression problem, not an unspecified bounded
relative support selection on the boundary of the hypothesis class. -/
@[expose] public section
namespace LastIterate.Applications.Squared
open Set MeasureTheory Real WorstCase ClassicalSteps

def RowUpdate {d : ℕ} {L B : ℝ} (H : Set (Ambient d)) (η : ℝ) (imp : Bool)
    (q : H × Observations d L B) (next : H) : Prop :=
  if imp then IsMinOn (fun v ↦ metricSq q.2.1.val (v-implicitPoint q.2.1.val q.1.val q.2.2.val η) η) H next
  else IsMinOn (fun v ↦ ‖v-(q.1.val-η•grad q.2.1.val q.2.2.val q.1.val)‖^2) H next

theorem kernels {d : ℕ} {L S B η : ℝ} (hL : 0≤L) (hB : 0≤B) (hη : 0<η)
    {H : Set (Ambient d)} (hc : IsClosed H) (hH : Convex ℝ H) (hw : ∀ w∈H,‖w‖≤S) (x₀ : H) (imp : Bool) :
    ∃ T : H × Observations d L B → H,Measurable T ∧ ∀q,RowUpdate H η imp q (T q) := by
  let z₀ : Observations d L B := (⟨0,by simpa using hL⟩,⟨0,by constructor <;> linarith⟩)
  cases imp with
  | true =>
    have hS := (norm_nonneg _).trans (hw _ x₀.2)
    obtain ⟨T,hm,hs⟩ := Localization.sample_prox (population (Measure.dirac z₀) hH hw x₀)
      hc hH ⟨_,x₀.2⟩ hη (show 0≤L*(L*S+B) by positivity)
    refine ⟨T,hm,fun q ↦ (metric_minimizer q.2.1.val q.1.val (T q).val q.2.2.val hη).mp (hs q).minimizes⟩
  | false =>
    let dest (q : H × Observations d L B) := q.1.val-η•grad q.2.1.val q.2.2.val q.1.val
    let T q := Localization.project hc hH ⟨_,x₀.2⟩ (dest q)
    have hm : Continuous dest := by unfold dest grad residual;fun_prop
    refine ⟨T,(Localization.project_continuous hc hH ⟨_,x₀.2⟩).measurable.comp hm.measurable,?_⟩
    intro q
    change IsMinOn (fun v ↦ ‖v-dest q‖^2) H (T q).val
    apply isMinOn_iff.mpr;intro v hv
    have h := Localization.project_reduces hc hH ⟨_,x₀.2⟩ (dest q) hv
    rw [norm_sub_rev (dest q) v] at h
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

theorem public_step {d : ℕ} {L S B η : ℝ} {H : Set (Ambient d)} (hw : ∀ w∈H,‖w‖≤S)
    (hη : 0<η) (imp : Bool) (q : H × Observations d L B) (y : H)
    (h : RowUpdate H η imp q y) {f : Ambient d → ℝ} (he : ∀ v∈H,f v=sampleLoss v q.2) :
    if imp then ExactAt H f q.1 y η else ProjectedAt H f q.1 y η (L*(L*S+B)) := by
  cases imp with
  | true =>
    have hh := (metric_minimizer q.2.1.val q.1.val y.val q.2.2.val hη).mpr h
    simp only [ite_true]
    apply isMinOn_iff.mpr;intro v hv
    rw [he y y.2,he v hv]
    exact isMinOn_iff.mp hh v hv
  | false =>
    refine ⟨grad q.2.1.val q.2.2.val q.1.val,slope_bound q.2.1.2 (hw _ q.1.2) (abs_le.mpr q.2.2.2),?_,h⟩
    intro v hv;rw [he _ q.1.2,he _ hv];exact support q.2.1.val q.1.val q.2.2.val v hv

end LastIterate.Applications.Squared

