module
public import LastIterate.Applications.ClassicalRuns
import all LastIterate.Lower.WorstCase
/-! Keeping r exactly and linearizing only the newly sampled f gives the
proximal subgradient update, with Lipschitz budget Gf+Gr. -/
@[expose] public section
namespace LastIterate.Applications
open Set MeasureTheory ClassicalSteps
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Set E} {x w g : E} {η Gf Gr : ℝ} {f r : E → ℝ}
noncomputable def linearized (f r : E → ℝ) (x g v : E) : ℝ := plane f x g v+r v
theorem partial_sandwich (hg : ‖g‖≤Gf) (hs : RelativeSupport H f x g)
    (hl : ∀ v∈H, |r x-r v|≤Gr*‖v-x‖) : ∀ v∈H, (f x+r x)-(Gf+Gr)*‖v-x‖≤linearized f r x g v ∧
      linearized f r x g v≤f v+r v := by
  have hM := sandwich (M:=plane f x g) hg (fun v hv ↦ ⟨le_rfl,hs v hv⟩)
  intro v hv;dsimp only [linearized]
  constructor
  · linarith only [(hM v hv).1,(le_abs_self (r x-r v)).trans (hl v hv)]
  · exact add_le_add (hM v hv).2 (le_refl _)

theorem partial_prox_iff (hη : 0<η) :
    IsMinOn (fun v ↦ linearized f r x g v+‖v-x‖^2/(2*η)) H w ↔
      IsMinOn (fun v ↦ r v+‖v-(x-η•g)‖^2/(2*η)) H w := by
  have eq (v) : linearized f r x g v+‖v-x‖^2/(2*η)=
      (r v+‖v-(x-η•g)‖^2/(2*η))+(f x-η*‖g‖^2/2) := by
    rw [squared_translate];dsimp [linearized,plane];field_simp;ring
  simp only [isMinOn_iff,eq,add_le_add_iff_right]
theorem partial_step (hη : 0<η) (hx : x∈H) (hw : w∈H) (hg : ‖g‖≤Gf)
    (hs : RelativeSupport H f x g) (hr : ConvexOn ℝ H r)
    (hl : ∀ v∈H, |r x-r v|≤Gr*‖v-x‖)
    (hw' : IsMinOn (fun v ↦ r v+‖v-(x-η•g)‖^2/(2*η)) H w) :
    ProximalModelStep H η (Gf+Gr) x w (linearized f r x g) (fun v ↦ f v+r v) :=
  ⟨hx,hw,(plane_convex hr.1).add hr,(partial_prox_iff hη).mpr hw',partial_sandwich hg hs hl⟩
omit [InnerProductSpace ℝ E] in
theorem partial_lipschitz {Gf Gr : NNReal} (hf : LipschitzOnWith Gf f H) (hr : LipschitzOnWith Gr r H) :
    LipschitzOnWith (Gf+Gr) (fun v ↦ f v+r v) H := hf.add hr
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem partial_risk {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (loss : E → Z → ℝ) (w : E) (r : E → ℝ) (hi : Integrable (loss w) μ) :
    populationRisk μ (fun v z ↦ loss v z+r v) w=populationRisk μ loss w+r w := by
  rw [populationRisk,populationRisk,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
end LastIterate.Applications
