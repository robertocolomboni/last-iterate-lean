module

public import LastIterate.Panel.LocalSlope
public import LastIterate.Panel.LocalSuffix

/-! # Discharging the source inputs of the panel floor, lag noise and score signs -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped BigOperators RealInnerProductSpace
universe u
variable {Ω A : Type*} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [MeasurableSpace A]
    {d q r : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit mΩ in
/-- A single, genuinely selected measurable family of anchors and slopes
supports the original risk and supplies the whole-window floor. -/
theorem selected_tangent_floor (p : PopulationLossOn H μ loss 1) (hH : Convex ℝ H)
    (hc : IsClosed H) (hD : Bornology.IsBounded H)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (W : ℕ → Ω → H) :
    ∃ A : Finset H, ∃ pick : H → A, ∃ h : A → Z → RowVector d, Measurable pick ∧
      (∀ a, Measurable (h a)) ∧
      (∀ a y,‖h a y‖≤1 ∧ RelativeSupport H (fun v ↦ loss v y) a.val.val (h a y)) ∧
      ∀ (s j:ℕ),0<j → ∀ (ω:Ω) (K u:ℝ),0≤K → 1≤u →
        panelMotion o η W s j ω ≤ K*η*sqrt (j*u) →
        let v := o.feasibleOrbit hη j (W s ω)
        let a := pick v
        ∀ i≤j, let M := populationRisk μ loss a.val + ⟪∫y,h a y ∂μ,(W (s+i) ω:RowVector d)-a.val⟫
          populationRisk μ loss v - (12*K^2+3)*η*u ≤ M ∧ M ≤ populationRisk μ loss (W (s+i) ω) := by
  obtain ⟨A,pick,h,hm,hh,hsub,hplane⟩ := panel_tangent p hH hc hD hη
  refine ⟨A,pick,h,hm,hh,hsub,?_⟩
  intro s j hj ω K u hK hu hmotion v a i hi M
  have ht := panel_tangent_floor o hη W s hj ω hu hK hmotion
    (fun x ↦ populationRisk μ loss a.val + ⟪∫y,h a y ∂μ,x-(a.val:RowVector d)⟫)
    (fun x hx ↦ ((hplane v).2 x hx).2) i hi
  exact ⟨ht,((hplane v).2 _ (W (s+i) ω).2).1⟩

theorem fixed_slope_absolute (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s₀ s j : ℕ} (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n) {C₀ u : ℝ} (hC : 0<C₀) (hu : 2≤u)
    (hmom : P[fun ω ↦ (panelMotion o η W s j ω)^u | run.filtration s₀] ≤ᵐ[P]
      fun _ ↦ (C₀*η*sqrt (j*u))^u)
    (U : Ω → A) (hU : Measurable[run.filtration s] U) (h : A → Z → RowVector d)
    (hm : Measurable (Function.uncurry h)) (hh : ∀ a y, ‖h a y‖ ≤ 1) :
    let K := exp 1*C₀
    ∃ B : Set Ω, MeasurableSet[run.filtration n] B ∧ CondSmall P (run.filtration s₀) B (6*exp (-u)) ∧
      ∀ ω∉B, ‖(W (s+j) ω:RowVector d)-W s ω‖ ≤ K*η*sqrt (j*u) ∧
        |∑ l∈Finset.range j, ⟪h (U ω) (z (s+l) ω)-∫y,h (U ω) y ∂μ,(W (s+l) ω:RowVector d)-W (s+j) ω⟫| ≤ 20*K*η*j*u := by
  simpa using masked_slope_absolute run o hη hs hj hn (mul_pos (exp_pos _) hC) hu Set.univ .univ
    (by simpa using panel_motion_exception run p o hη hj hn hC (by linarith : 0<u) hmom) U hU h hm hh

/-- A single numerical choice supplies the complete sign theorem as well
as its application to the original observations and the independent row.
No sign estimate is a premise. -/
theorem sampled_suffix_signs_complete (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) :
    ∃ c C γ : ℝ, ∃ Q : ℕ, 0<c ∧ 0<C ∧ 0<γ ∧ 8≤Q ∧ OneSidedSignConclusions.{u} c C γ Q ∧
    ∀ {s J : ℕ},s+J≤n → ∀ {K : Ω → Fin r → ℕ}, Measurable K →
    Indep (MeasurableSpace.comap K inferInstance) (seed.field ⊔ ⨆ i:Fin n,mZ.comap (z i.val)) P →
    (∀ᵐ ω ∂P,∃ t, 1≤t ∧ GeometricSchedule Q t (K ω) ∧ ∀ i,K ω i≤J) →
    ∀ U : Ω → A, Measurable[run.filtration (n-J)] U → ∀ Y : A → Z → RowVector q,
    Measurable (Function.uncurry Y) → (∀ a, ∃ B:ℝ, ∀ z, ‖Y a z‖≤B) →
    (∀ a,(∫z,Y a z ∂μ)=0) → C*((q:ℝ)+1)≤r →
    ∃ B : Set Ω, MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap K inferInstance] B ∧
      CondSmall P (run.filtration s) B (exp (-c*r)) ∧ ∀ᵐ ω ∂P, ω∉B → ∀ v,
        γ*r ≤ weakPassCount (fun b ↦ ∑ l∈Finset.range (K ω b),Y (U ω) (z (n-K ω b+l) ω))
          v (scoreCap μ (Y (U ω)) v) := by
  obtain ⟨c,C,γ,Q,hc,hC,hγ,hQ,hs⟩ := sign_theorem_complete.{u}
  exact ⟨c,C,γ,Q,hc,hC,hγ,hQ,hs,fun h _ hK hi hd U hU Y hm hb hz hr ↦
    sampled_suffix_signs run hs h hK hi hd U hU Y hm hb hz hr⟩

end LastIterate.Panel
