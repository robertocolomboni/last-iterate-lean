module
public import LastIterate.OraclePanel.Fixed
/-! Actual stopped-horizon oracle inputs. At a date before a prescribed
comparison opens its kernel, score and forecast error estimates are not
used. No data supplied for unrealized alternate opening histories. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace
variable {Ω T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k r n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ} {η : ℝ}

structure ActualCoupling (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H)
    (o : ProxObjective H F) (hη : 0<η) (n : ℕ) (J : Ω → ℕ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ ((n-J ω:ℕ):WithTop ℕ)))
    (w : Fin k → Ω → H) (g : Ω → RowVector d) (b : Ω → ℝ)
    (X : ℕ → Ω → Packet d k) (U : Ω → T) (κ : Kernel T (Packet d k)) : Prop where
  old : ∀ i,Measurable[hτ.measurableSpace] (w i)
  grad : Measurable[hτ.measurableSpace] g
  offset : Measurable[hτ.measurableSpace] b
  parameter : Measurable[hτ.measurableSpace] U
  adapted : ∀ t<n,Measurable[ℱ (t+1)] (X t)
  fresh : ∀ t<n,∀ᵐ ω ∂P,n-J ω≤t → newLaw P ℱ X t ω=κ (U ω)
  means : ∀ᵐ ω ∂P,LawSpec (κ (U ω)) (g ω) (meanSlacks F w g b ω)
  slope_cap : ∀ t<n,∀ᵐ ω ∂P,n-J ω≤t → ‖(X t ω).1‖≤1
  plane : ∀ᵐ ω ∂P,∀ y∈H,let q := o.feasibleOrbit hη (J ω) (W (n-J ω) ω)
    (b ω+⟪y,g ω⟫≤F y) ∧ F q-supportSlope H F q*‖y-q‖-3*η≤b ω+⟪y,g ω⟫
  step : ∀ᵐ ω ∂P,∀ t,n-J ω≤t → t<n → ∀ i,
    2*η*(⟪(X t ω).1,(W t ω:RowVector d)-w i ω⟫-(X t ω).2 i) ≤
      ‖(W t ω:RowVector d)-w i ω‖^2-‖(W (t+1) ω:RowVector d)-w i ω‖^2+η^2

/-- The forecast is the actual length j(ω). Increments may be set to
zero before that forecast opens, making integrability off the update
range immaterial. Its conditional mean is required only inside. -/
def ActualCompare (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H)
    (o : ProxObjective H F) (hη : 0<η) (n : ℕ) (j : Ω → ℕ) (A : ℝ) : Prop :=
  ∃ ξ : ℕ → Ω → ℝ,(∀ t<n,Measurable[ℱ (t+1)] (ξ t)) ∧ (∀ t<n,Integrable (ξ t) P) ∧
    (∀ t<n,∀ᵐ ω ∂P,n-j ω≤t → P[ξ t|ℱ t] ω=0) ∧
    (∀ t<n,∀ᵐ ω ∂P,n-j ω≤t → |ξ t ω|≤A*‖(W t ω:RowVector d)-o.feasibleOrbit hη (j ω) (W (n-j ω) ω)‖) ∧
    ∀ᵐ ω ∂P,∀ t,n-j ω≤t → t<n → let q := o.feasibleOrbit hη (j ω) (W (n-j ω) ω)
      2*η*(F (W t ω)-F q)≤‖(W t ω:RowVector d)-q‖^2-‖(W (t+1) ω:RowVector d)-q‖^2+η^2+2*η*ξ t ω

universe v a
def StoppedOracleUniform (C₀ A c C γ : ℝ) (Q : ℕ) : Prop :=
  ∀ {Ω : Type v} {T : Type a} [mΩ : MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {d k r n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ} {η : ℝ}
    (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (_ : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (_ : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    (σ J L : Ω → ℕ) (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω:WithTop ℕ)))
    (hJ : Measurable[hσ.measurableSpace] J) (_ : Measurable[hσ.measurableSpace] L)
    (hvJ : ∀ ω,0<J ω ∧ σ ω+J ω≤n ∧ 0<L ω ∧ ∀ i:Fin r,2*(L ω*Q^i.val)≤J ω)
    (_ : C*((d:ℝ)+k+2)≤r) {u v : ℝ} (_ : 2≤u)
    (a : Ω → Fin r → ℕ) (_ : Measurable a) (_ : ConditionalPanelRow P (ℱ n) Q r L a)
    (_ : ∀ j,0<j → ∀ p:ℝ,2≤p → ∀ᵐ ω ∂P,j≤J ω →
      P[fun w ↦ (panelMotion o η W (n-j) j w)^p|hσ.measurableSpace] ω≤(C₀*η*sqrt (j*p))^p)
    (w : Fin k → Ω → H) (g : Ω → RowVector d) (b : Ω → ℝ)
    (X : ℕ → Ω → Packet d k) (U : Ω → T) (κ : Kernel T (Packet d k)) [IsMarkovKernel κ],
    let hτ := future_known_stopping ℱ hσ (τ:=fun ω ↦ n-J ω) (measurable_const.sub hJ)
      (fun ω ↦ by have := (hvJ ω).2.1;change σ ω≤n-J ω;omega)
    ActualCoupling P ℱ W o hη n J hτ w g b X U κ →
    (∀ i:Fin r,ActualCompare P ℱ W o hη n (fun ω ↦ 2*(L ω*Q^i.val)) A) →
    let good ω := PanelVariation (fun l ↦ value o hη W n l ω) n (σ ω) (J ω) (fun i:Fin r ↦ 2*(L ω*Q^i.val)) v →
      LocalConclusions F η γ C v u (baseRisk o hη W n (σ ω) ω) (W n ω) (a ω)
        (fun i ↦ w i ω) (fun i ↦ W (n-a ω i) ω)
    let bound := C*(r+1)*exp (-u)+C*exp (-c*r)
    (∃ B : Set Ω,MeasurableSet[ℱ n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P hσ.measurableSpace B bound ∧ ∀ᵐ ω ∂P,ω∉B → good ω) ∧
      ∃ D : Set Ω,MeasurableSet D ∧ CondSmall P hσ.measurableSpace D bound ∧ ∀ ω∉D,good ω
end LastIterate.OraclePanel
