module
public import LastIterate.OraclePanel.CellLaw
public import LastIterate.OraclePanel.StoppedData
/-! Recover the fixed-length forecast inputs and motion directly on a
non-null realized prescription cell. No assumptions on unused lengths. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace ProbabilityTheory
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ} {η : ℝ}

theorem compare_on_cell (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (o : ProxObjective H F) (hη : 0<η)
    {a : Ω → ℕ} {A : ℝ} (hf : ActualCompare P ℱ W o hη n a A) {s j : ℕ} (hs : s+j≤n)
    {I : Set Ω} (hI : MeasurableSet[ℱ s] I) (hp : P I≠0) (he : ∀ ω∈I,a ω=j) :
    ForecastCompare P[|I] ℱ W o hη n j A := by
  obtain ⟨ξ,hm,hi,hc,hb,hs'⟩ := hf
  have hI' := ℱ.le s _ hI
  refine ⟨fun i ↦ ξ (n-j+i),fun i hi' ↦ hm _ (by omega),?_,?_,?_⟩
  · intro i hi'
    have hn : n-j+i<n := by omega
    have hl := cell_condExp (ℱ.le (n-j+i)) (ℱ.mono (by omega : s≤n-j+i) _ hI) hp (hi _ hn)
    refine hl.trans ((cell_ae hI').mpr ?_)
    filter_upwards [hc _ hn] with ω hw hω
    exact hw (by rw [he ω hω];omega)
  · intro i hi'
    apply (cell_ae hI').mpr
    filter_upwards [hb (n-j+i) (by omega)] with ω hw hω
    rw [he ω hω] at hw
    exact hw (by omega)
  · apply (cell_ae hI').mpr
    filter_upwards [hs'] with ω hw hω i hi'
    rw [he ω hω] at hw
    exact hw _ (by omega) (by omega)

theorem motion_on_cell (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (hW : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (hd : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    {σ J : Ω → ℕ} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω:WithTop ℕ))) {s L : ℕ} (hs : s+L≤n)
    {I : Set Ω} (hI : MeasurableSet[ℱ s] I) (hp : P I≠0) (he : ∀ ω∈I,σ ω=s ∧ J ω=L)
    {C₀ u : ℝ} (hC₀ : 0<C₀) (hu : 2≤u)
    (hmom : ∀ j,0<j → ∀ᵐ ω ∂P,j≤J ω →
      P[fun w ↦ (panelMotion o η W (n-j) j w)^u|hσ.measurableSpace] ω≤(C₀*η*sqrt (j*u))^u) :
    MotionBudget P[|I] ℱ W o univ s n L η (exp 1*C₀) u := by
  let : IsProbabilityMeasure P[|I] := cond_isProbabilityMeasure hp
  intro j hj hjL
  rw [univ_inter]
  have hjn : n-j+j≤n := by omega
  have hX := (motion_measurable ℱ W hW o hη hj hjn).mono (ℱ.le _) le_rfl
  have hB := motion_bounds W o hη hd (s:=n-j) hj
  have hIn := integrable_bounded_rpow (P:=P) hX (fun w ↦ (hB w).1) (.of_forall fun w ↦ (hB w).2) (by linarith : 0≤u)
  have eq : ∀ᵐ w ∂P,σ w=s → P[fun ω ↦ (panelMotion o η W (n-j) j ω)^u|hσ.measurableSpace] w =
      P[fun ω ↦ (panelMotion o η W (n-j) j ω)^u|ℱ s] w := by
    apply (ae_restrict_iff' (ℱ.le s _ (show MeasurableSet[ℱ s] {ω | σ ω=s} by
      simpa using hσ.measurableSet_eq_of_countable s))).mp
    simpa [Filter.EventuallyEq] using condExp_stopping_time_ae_eq_restrict_eq_of_countable
      (μ:=P) (f:=fun ω ↦ (panelMotion o η W (n-j) j ω)^u) hσ s
  apply motion_exception ℱ W hW o hη hd hj hjn hC₀ (by linarith : 0<u)
  have hh := cell_condExp (ℱ.le s) hI hp hIn
  refine hh.le.trans ((cell_ae (ℱ.le s _ hI)).mpr ?_)
  filter_upwards [eq,hmom j hj] with w hw hv hi
  rw [←hw (he w hi).1]
  exact hv ((he w hi).2 ▸ hjL)
end LastIterate.OraclePanel
