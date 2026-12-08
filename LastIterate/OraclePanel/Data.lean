module
public import LastIterate.OraclePanel.Forecast
public import LastIterate.OraclePanel.Signed
public import LastIterate.OraclePanel.ChosenSign
public import LastIterate.OraclePanel.Finish
public import LastIterate.Panel.LocalMain
/-! Public inputs for the local oracle comparison. Forecast innovations
are indexed separately by their actual forecast, not by an independent
copy of the learner. Older points and the common plane are past-selected. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace
variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {d k n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ}
    {η : ℝ}

noncomputable def value (o : ProxObjective H F) (hη : 0<η) (W : ℕ → Ω → H) (n s : ℕ) (w : Ω) :=
  (F (o.feasibleOrbit hη (n-s) (W s w))-sInf (F '' H))/η
noncomputable def baseRisk (o : ProxObjective H F) (hη : 0<η) (W : ℕ → Ω → H) (n s : ℕ) (w : Ω) :=
  F (o.feasibleOrbit hη (n-s) (W s w))
omit mΩ in
theorem value_units (o : ProxObjective H F) (hη : 0<η) (W : ℕ → Ω → H) (n s : ℕ) (w : Ω) :
    sInf (F '' H)+η*value o hη W n s w=baseRisk o hη W n s w := by unfold value baseRisk;field_simp;ring
omit mΩ in
theorem value_window (o : ProxObjective H F) (hη : 0<η) (W : ℕ → Ω → H) {n j : ℕ} (hj : j≤n) (w : Ω) :
    F (o.feasibleOrbit hη j (W (n-j) w))=sInf (F '' H)+η*value o hη W n (n-j) w := by
  rw [value_units,baseRisk,show n-(n-j)=j by omega]

def ForecastCompare (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (o : ProxObjective H F)
    (hη : 0<η) (n j : ℕ) (A : ℝ) : Prop :=
  ∃ ξ : ℕ → Ω → ℝ,(∀ i<j,Measurable[ℱ (n-j+i+1)] (ξ i)) ∧
    (∀ i<j,P[ξ i|ℱ (n-j+i)]=ᵐ[P] 0) ∧
    (∀ i<j,∀ᵐ w ∂P,|ξ i w|≤A*‖(W (n-j+i) w:RowVector d)-o.feasibleOrbit hη j (W (n-j) w)‖) ∧
    ∀ᵐ w ∂P,∀ i<j,let q := o.feasibleOrbit hη j (W (n-j) w)
      2*η*(F (W (n-j+i) w)-F q) ≤ ‖(W (n-j+i) w:RowVector d)-q‖^2-‖(W (n-j+i+1) w:RowVector d)-q‖^2+
        η^2+2*η*ξ i w

def MotionBudget (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (o : ProxObjective H F)
    (I : Set Ω) (s n J : ℕ) (η K u : ℝ) : Prop :=
  ∀ j,0<j → j≤J → CondSmall P (ℱ s) (I∩{w | K*η*sqrt (j*u)≤panelMotion o η W (n-j) j w}) (exp (-u))

noncomputable def meanSlacks (F : RowVector d → ℝ) (w : Fin k → Ω → H) (g : Ω → RowVector d)
    (b : Ω → ℝ) (ω : Ω) (i : Fin k) := F (w i ω)-(b ω+⟪(w i ω:RowVector d),g ω⟫)

structure Coupling (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H)
    (o : ProxObjective H F) (hη : 0<η) (n J : ℕ) (I : Set Ω) (w : Fin k → Ω → H)
    (g : Ω → RowVector d) (b : Ω → ℝ) (X : ℕ → Ω → Packet d k) (U : Ω → A)
    (κ : Kernel A (Packet d k)) : Prop where
  old : ∀ i,Measurable[ℱ (n-J)] (w i)
  grad : Measurable[ℱ (n-J)] g
  offset : Measurable[ℱ (n-J)] b
  parameter : Measurable[ℱ (n-J)] U
  adapted : ∀ i<J,Measurable[ℱ (n-J+i+1)] (X (n-J+i))
  fresh : ∀ i<J,newLaw P ℱ X (n-J+i)=ᵐ[P] fun ω ↦ κ (U ω)
  means : ∀ᵐ ω ∂P,LawSpec (κ (U ω)) (g ω) (meanSlacks F w g b ω)
  slope_cap : ∀ i<J,∀ᵐ ω ∂P,‖(X (n-J+i) ω).1‖≤1
  plane : ∀ᵐ ω ∂P,ω∈I → ∀ y∈H,let q := o.feasibleOrbit hη J (W (n-J) ω)
    (b ω+⟪y,g ω⟫≤F y) ∧ F q-supportSlope H F q*‖y-q‖-3*η≤b ω+⟪y,g ω⟫
  step : ∀ᵐ ω ∂P,ω∈I → ∀ t,n-J≤t → t<n → ∀ i,
    2*η*(⟪(X t ω).1,(W t ω:RowVector d)-w i ω⟫-(X t ω).2 i) ≤
      ‖(W t ω:RowVector d)-w i ω‖^2-‖(W (t+1) ω:RowVector d)-w i ω‖^2+η^2

omit mΩ in
theorem obj_meas (o : ProxObjective H F) : Measurable (fun x:H ↦ F x) := by
  obtain ⟨_,h⟩ := o.lipschitz
  exact (continuousOn_iff_continuous_domRestrict.mp h.continuousOn).measurable
noncomputable def floorCoeff (K A : ℝ) := 17*K^2+8*A*K+5
end LastIterate.OraclePanel
