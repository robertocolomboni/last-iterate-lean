module
public import LastIterate.Lower.TruncatedSharp
import all LastIterate.Lower.SmallStep
/-! Pull the actual constrained truncated update and its excess back
from a finite segment in any positive ambient dimension. -/
@[expose] public section
namespace LastIterate.SmallStep.TruncatedRay
open Set Real MeasureTheory ProbabilityTheory Applications ClassicalSteps
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E} {R : ℝ}
def interval (e : E) (R : ℝ) := (fun a : ℝ ↦ a•e) '' Icc 0 R
theorem segment_coords (he : ‖e‖=1) {w : E} (hw : w∈interval e R) : ⟪e,w⟫∈Icc 0 R ∧ ⟪e,w⟫•e=w := by
  obtain ⟨a,ha,rfl⟩ := hw;rw [coord_line he];exact ⟨ha,rfl⟩
theorem segment_cost (he : ‖e‖=1) (x q g c η : ℝ) :
    trunc (fun w : E ↦ g*⟪e,w⟫) (x•e) (g•e) c (q•e)+‖q•e-x•e‖^2/(2*η) =
      trunc (fun v : ℝ ↦ g*v) x g c q+‖q-x‖^2/(2*η) := by
  simp only [trunc,plane,←sub_smul,real_inner_smul_left,coord_line he,norm_smul,he,mul_one,Real.inner_apply]
theorem segment_excess {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (loss : ℝ → Z → ℝ) (he : ‖e‖=1)
    (w : E) :
    excessRisk (interval e R) μ (fun v ↦ loss ⟪e,v⟫) w=excessRisk (Icc 0 R) μ loss ⟪e,w⟫ := by
  have img : populationRisk μ (fun v ↦ loss ⟪e,v⟫) '' interval e R=populationRisk μ loss '' Icc 0 R := by
    ext t;constructor
    · rintro ⟨v,hv,rfl⟩;exact ⟨_,(segment_coords he hv).1,rfl⟩
    · rintro ⟨x,hx,rfl⟩;exact ⟨x•e,⟨x,hx,rfl⟩,by simp only [populationRisk,coord_line he]⟩
  simp only [excessRisk,optimalRisk,img];rfl
variable [MeasurableSpace E] [BorelSpace E]
structure SegmentRun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (e : E)
    (g : ℕ → Ω → ℝ) (R x₀ η : ℝ) (n : ℕ) where
  W : ℕ → Ω → E
  floorValue : ℕ → Ω → ℝ
  terminal_measurable : Measurable (W n)
  initial : ∀ᵐ w ∂P,W 0 w=x₀•e
  feasible : ∀ᵐ w ∂P,∀ i≤n,W i w∈interval e R
  lower : ∀ᵐ w ∂P,∀ i<n,∀ v∈interval e R,floorValue i w≤g i w*⟪e,v⟫
  minimizes : ∀ᵐ w ∂P,∀ i<n,IsMinOn (fun v ↦ trunc (fun y ↦ g i w*⟪e,y⟫) (W i w)
    (g i w•e) (floorValue i w) v+‖v-W i w‖^2/(2*η)) (interval e R) (W (i+1) w)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℝ} {x₀ η : ℝ} {n : ℕ}
noncomputable def pull (r : SegmentRun P e a R x₀ η n) (he : ‖e‖=1) : BoundedRun P a R x₀ η n where
  W i w := ⟪e,r.W i w⟫
  floorValue := r.floorValue
  terminal_measurable := (continuous_const.inner continuous_id).measurable.comp r.terminal_measurable
  initial := by filter_upwards [r.initial] with w hw;rw [hw,coord_line he]
  feasible := r.feasible.mono fun w h i hi ↦ (segment_coords he (h i hi)).1
  lower := by
    filter_upwards [r.lower] with w hw;intro i hi v hv
    simpa only [coord_line he] using hw i hi (v•e) ⟨v,hv,rfl⟩
  minimizes := by
    filter_upwards [r.minimizes,r.feasible] with w hm hf;intro i hi;apply isMinOn_iff.mpr;intro v hv
    obtain ⟨x,_,hx⟩ := hf i hi.le
    obtain ⟨y,_,hy⟩ := hf (i+1) hi
    have hh := isMinOn_iff.mp (hm i hi) (v•e) ⟨v,hv,rfl⟩
    rw [←hx,←hy,segment_cost he,segment_cost he] at hh
    simpa only [←hx,←hy,coord_line he] using hh
theorem pull_excess (r : SegmentRun P e a R x₀ η n) (he : ‖e‖=1)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (loss : ℝ → Z → ℝ) :
    (fun w ↦ excessRisk (interval e R) μ (fun v ↦ loss ⟪e,v⟫) (r.W n w)) =ᵐ[P]
      fun w ↦ excessRisk (Icc 0 R) μ loss ((pull r he).W n w) :=
  Filter.Eventually.of_forall fun w ↦ segment_excess μ loss he (r.W n w)

theorem truncated_embedded {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {D G η δ : ℝ} (he : ‖e‖=1) (hn : 0<n) (hD : 0<D) (hG : 0<G) (hη : 0<η) (hδ : 0<δ) (hδ' : δ≤1/8)
    {z : ℕ → Ω₁ → Bool} (slow : SegmentRun P₀ e (fun _ _ ↦ slowSlope n D G η) D D η n)
    (noise : SegmentRun P₁ e (fun i w ↦ signedSlope G (z i w)) (n*η*G) 0 η n)
    (hz : ∀ i<n,Measurable (z i)) (hi : iIndepFun (fun i : Fin n ↦ z i.val) P₁) (hl : ∀ i<n,P₁.map (z i)=coin) :
    let X := fun w ↦ excessRisk (interval e D) slowLaw (fun v ↦ slowLoss (slowSlope n D G η) ⟪e,v⟫) (slow.W n w)
    let Y := fun w ↦ excessRisk (interval e (n*η*G)) coin (fun v ↦ signedLoss G ⟪e,v⟫) (noise.W n w)
    (min (D*G) (D^2/(n*η))+η*G^2)/16≤max (∫ w,X w ∂P₀) (∫ w,Y w ∂P₁) ∧
    (min (D*G) (D^2/(n*η))+η*G^2*min (n:ℝ) (log (exp 1/δ)))/40≤max (upperQuantile P₀ X δ) (upperQuantile P₁ Y δ) := by
  dsimp only
  have e₀ := pull_excess slow he slowLaw (slowLoss (slowSlope n D G η))
  have e₁ := pull_excess noise he coin (signedLoss G)
  rw [integral_congr_ae e₀,integral_congr_ae e₁,quantile_congr e₀,quantile_congr e₁]
  exact truncated_sharp hn hD hG hη hδ hδ' (pull slow he) (pull noise he) hz hi hl
end LastIterate.SmallStep.TruncatedRay
