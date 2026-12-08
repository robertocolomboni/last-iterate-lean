module
public import LastIterate.OraclePanel.Data
/-! Fixed-prescription oracle statement for the conditional stopping-time transfer. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace
universe v a
def FixedOracleUniform (C₀ A c C γ : ℝ) (Q : ℕ) : Prop :=
  ∀ {Ω : Type v} {T : Type a} [mΩ : MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {d k r n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ} {η : ℝ}
    (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (_ : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (_ : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    {s J t : ℕ} (_ : 0<J) (_ : s+J≤n) (_ : 0<t) (_ : ∀ i:Fin r,2*(t*Q^i.val)≤J)
    (_ : C*((d:ℝ)+k+2)≤r) {u v : ℝ} (_ : 2≤u)
    (I : Set Ω) (_ : MeasurableSet[ℱ s] I) (_ : MotionBudget P ℱ W o I s n J η (exp 1*C₀) u)
    (a : Ω → Fin r → ℕ) (_ : Measurable a) (_ : P.map a=Cross.rowLaw Q r t)
    (_ : Indep (ℱ n) (MeasurableSpace.comap a inferInstance) P)
    (w : Fin k → Ω → H) (g : Ω → RowVector d) (b : Ω → ℝ) (X : ℕ → Ω → Packet d k)
    (U : Ω → T) (κ : Kernel T (Packet d k)) [IsMarkovKernel κ]
    (_ : Coupling P ℱ W o hη n J I w g b X U κ)
    (_ : ∀ i:Fin r,ForecastCompare P ℱ W o hη n (2*(t*Q^i.val)) A),
    ∃ B : Set Ω,MeasurableSet[ℱ n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P (ℱ s) B (C*(r+1)*exp (-u)+C*exp (-c*r)) ∧
      ∀ᵐ ω ∂P,ω∈I → ω∉B →
        PanelVariation (fun l ↦ value o hη W n l ω) n s J (fun i:Fin r ↦ 2*(t*Q^i.val)) v →
        LocalConclusions F η γ C v u (baseRisk o hη W n s ω) (W n ω) (a ω)
          (fun i ↦ w i ω) (fun i ↦ W (n-a ω i) ω)
end LastIterate.OraclePanel
