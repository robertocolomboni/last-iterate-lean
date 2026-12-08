module
public import LastIterate.MainModels
public import LastIterate.MeasurableProx
/-! An explicit input contract for the model-generated specialization.
In particular, measurability of the random model on Ω × H uses the
history after observing the current example, not the full ambient field.
It supplies, and is not required by, the abstract one-step theorem. -/
@[expose] public section
namespace LastIterate.Paper
open Set MeasureTheory ProbabilityTheory Signs
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d n : ℕ}
  {P : Measure Ω} {μ : Measure Z} {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ}
  {η G D : ℝ} {x₀ : H} {z : ℕ → Ω → Z} {W : ℕ → Ω → H} {seed : InitialInformation Ω}
  {M : ℕ → Ω → RowVector d → ℝ}
def Data (H : Set (RowVector d)) (μ : Measure Z) (loss : RowVector d → Z → ℝ) (G : ℝ) : Prop :=
  H.Nonempty ∧ IsClosed H ∧ Convex ℝ H ∧ PopulationLossOn H μ loss G ∧
    ∃ u∈H,IsMinOn (populationRisk μ loss) H u
abbrev modelHistory (seed : InitialInformation Ω) (z : ℕ → Ω → Z) (n : ℕ) :=
  sampleHistory seed.field (fun i : Fin n ↦ mZ.comap (z i.val))
structure ModelInput (P : Measure Ω) (μ : Measure Z) (H : Set (RowVector d)) (loss : RowVector d → Z → ℝ)
    (η G D : ℝ) (n : ℕ) (x₀ : H) (seed : InitialInformation Ω) (z : ℕ → Ω → Z)
    (W : ℕ → Ω → H) (M : ℕ → Ω → RowVector d → ℝ) : Prop where
  positive : 0<η
  seed_le : seed.field≤mΩ
  observed : ∀ i : Fin n,Measurable (z i.val)
  iid : iIndepFun (fun i : Fin n ↦ z i.val) P
  law : ∀ i : Fin n,P.map (z i.val)=μ
  independent : Indep seed.field (⨆ i : Fin n,mZ.comap (z i.val)) P
  initial : ∀ᵐ w ∂P,W 0 w=x₀
  adapted : ∀ t≤n,Measurable[modelHistory seed z n t] (W t)
  radius : Metric.infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D
  modelMeasurable : ∀ i<n,Measurable[(modelHistory seed z n (i+1)).prod inferInstance]
     (fun q : Ω × H ↦ M i q.1 q.2)
  modelLsc : ∀ i<n,∀ᵐ w ∂P,LowerSemicontinuousOn (M i w) H
  update : ∀ i<n,∀ᵐ w ∂P,ProximalModelStep H η G (W i w) (W (i+1) w) (M i w) (fun u ↦ loss u (z i w))

theorem model_run (h : ModelInput P μ H loss η G D n x₀ seed z W M) :
    FiniteSampleRun P μ H loss η G n x₀ seed W z :=
  ⟨h.seed_le,h.observed,h.iid,h.law,h.independent,h.initial,h.adapted,
    modelSteps_ae h.positive (fun i w ↦ (W i w:RowVector d)) z loss M h.update⟩

theorem model_three (h : ModelInput P μ H loss η G D n x₀ seed z W M) {i : ℕ} (hi : i<n) :
    ∀ᵐ w ∂P,∀ u∈H,2*η*(M i w (W (i+1) w)-M i w u)≤
      ‖(W i w:RowVector d)-u‖^2-‖(W (i+1) w:RowVector d)-u‖^2-‖(W (i+1) w:RowVector d)-W i w‖^2 := by
  filter_upwards [h.update i hi] with w hw
  exact fun u hu ↦ proximal_three_point h.positive hw.next_mem hu hw.convex_model hw.minimizes
end LastIterate.Paper
