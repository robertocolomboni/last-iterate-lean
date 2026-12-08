module
public import LastIterate.Applications.Squared
public import LastIterate.Applications.Classical
public import LastIterate.Localization.Updates
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.PublicProx

/-! The actual Euclidean feature ball and bounded responses, without an
ambient global Lipschitz assumption on the stochastic quadratic. -/
@[expose] public section
namespace LastIterate.Applications.Squared
open Set MeasureTheory Real WorstCase ClassicalSteps
open scoped RealInnerProductSpace

abbrev Observations (d : ℕ) (L B : ℝ) :=
  ↥{u : Ambient d | ‖u‖≤L} × ↥(Icc (-B) B)
noncomputable def sampleLoss {d : ℕ} {L B : ℝ} (w : Ambient d) (z : Observations d L B) : ℝ :=
  loss z.1.val z.2.val w
noncomputable def problem {d : ℕ} (H : Set (Ambient d)) (L B : ℝ) (x₀ : H) : Problem d :=
  ⟨⟨Observations d L B,inferInstance⟩,H,sampleLoss,x₀⟩

theorem loss_measurable {d : ℕ} {L B : ℝ} (H : Set (Ambient d)) :
    Measurable (fun q : H × Observations d L B ↦ sampleLoss q.1.val q.2) := by
  have h : Continuous (fun q : H × Observations d L B ↦ sampleLoss q.1.val q.2) := by
    unfold sampleLoss loss residual;fun_prop
  exact h.measurable

theorem population {d : ℕ} {L S B : ℝ} (μ : Measure (Observations d L B)) [IsProbabilityMeasure μ]
    {H : Set (Ambient d)} (hH : Convex ℝ H) (hw : ∀ w∈H,‖w‖≤S) (x₀ : H) :
    PopulationLossOn H μ sampleLoss (L*(L*S+B)) := by
  refine ⟨loss_measurable H,fun z ↦ convex hH _ _,fun v hv w hw' z ↦
    lipschitz z.1.2 hw (abs_le.mpr z.2.2) v hv w hw',x₀,x₀.2,?_⟩
  apply (integrable_const ((L*S+B)^2/2)).mono' ((loss_measurable H).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  apply Filter.Eventually.of_forall;intro z
  change ‖loss z.1.val z.2.val x₀‖≤_
  have ha : |residual z.1.val z.2.val x₀|≤L*S+B := (abs_sub ..).trans (add_le_add
    ((abs_real_inner_le_norm ..).trans (mul_le_mul z.1.2 (hw _ x₀.2) (norm_nonneg _)
      ((norm_nonneg _).trans z.1.2))) (abs_le.mpr z.2.2))
  have hb := sq_le_sq.mpr (ha.trans (le_abs_self _))
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤loss z.1.val z.2.val x₀ by unfold loss;positivity)]
  unfold loss;linarith only [hb]

noncomputable def regressionInstance {d : ℕ} {L S B : ℝ} (μ : Measure (Observations d L B)) [IsProbabilityMeasure μ]
    {H : Set (Ambient d)} (hc : IsClosed H) (hH : Convex ℝ H) (hw : ∀ w∈H,‖w‖≤S) (x₀ : H)
    (hG : 0≤L*(L*S+B)) : Instance d (2*S) (L*(L*S+B)) := by
  let p := population μ hH hw x₀
  have hK : IsCompact H := Metric.isCompact_of_isClosed_isBounded hc
    ((Metric.isBounded_closedBall (x := (0 : Ambient d)) (r := S)).subset (fun x hx ↦ by simpa using hw x hx))
  have hmin₀ := hK.exists_isMinOn ⟨_,x₀.2⟩ (p.lipschitzOnWith hG).continuousOn
  refine ⟨problem H L B x₀,μ,‹IsProbabilityMeasure μ›,p,hc,hH,hmin₀,?_⟩
  obtain ⟨a,ha,hmin⟩ := hmin₀
  apply (Metric.infDist_le_dist_of_mem (s:=riskMinimizers H μ sampleLoss)
    (show a∈_ from ⟨ha,(optimalRisk_eq_of_min ha hmin).symm⟩)).trans
  change dist (x₀:Ambient d) a≤2*S
  rw [dist_eq_norm];exact (norm_sub_le ..).trans (by linarith only [hw _ x₀.2,hw _ ha])

end LastIterate.Applications.Squared

