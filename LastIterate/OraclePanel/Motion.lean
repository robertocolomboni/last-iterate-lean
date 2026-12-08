module
public import LastIterate.Panel.LocalComparison
/-! Input motion moments and stopped scalar innovations on an arbitrary
enlarged filtration; no representation by sample losses or learner seeds. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped RealInnerProductSpace BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ} {η : ℝ}

theorem motion_measurable (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (hW : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) {s j : ℕ} (hj : 0<j) (hn : s+j≤n) :
    Measurable[ℱ (s+j)] (panelMotion o η W s j) := by
  have hw (i) (hi : i≤s+j) : Measurable[ℱ (s+j)] (fun ω ↦ (W i ω:RowVector d)) :=
    measurable_subtype_coe.comp ((hW i (by omega)).mono (ℱ.mono hi) le_rfl)
  have hM : Measurable[ℱ (s+j)] (windowMotion W s j) := by
    let : MeasurableSpace Ω := ℱ (s+j)
    exact Finset.measurable_range_sup'' (fun i (hi:i≤j) ↦ ((hw (s+i) (by omega)).sub (hw s (by omega))).norm)
  exact hM.add ((o.proxDisplacement_lipschitz (mul_pos (Nat.cast_pos.mpr hj) hη)).continuous.measurable.comp (hw s (by omega)))

omit mΩ in
theorem motion_bounds (W : ℕ → Ω → H) (o : ProxObjective H F) (hη : 0<η)
    (hD : ∀ x y:H,‖(x:RowVector d)-y‖≤2) {s j : ℕ} (hj : 0<j) (ω : Ω) :
    0≤panelMotion o η W s j ω ∧ panelMotion o η W s j ω≤4 := by
  change 0≤windowMotion W s j ω+_ ∧ windowMotion W s j ω+_≤_
  have hm : windowMotion W s j ω≤2 := Finset.sup'_le _ _ (fun _ _ ↦ hD _ _)
  have hn : 0≤windowMotion W s j ω := (norm_nonneg _).trans (Finset.le_sup' (s:=Finset.range (j+1))
    (b:=0) (fun l ↦ ‖(W (s+l) ω:RowVector d)-W s ω‖) (by simp))
  rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hj) hη)]
  have hR := hD (W s ω) ⟨_,(o.prox_spec (mul_pos (Nat.cast_pos.mpr hj) hη) (W s ω)).1⟩
  dsimp only at hR
  constructor
  · positivity
  · linarith only [hm,hR]

theorem motion_exception (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (hW : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (hD : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    {s j : ℕ} (hj : 0<j) (hn : s+j≤n) {m : MeasurableSpace Ω} {C₀ u : ℝ} (hC : 0<C₀) (hu : 0<u)
    (h : P[fun ω ↦ (panelMotion o η W s j ω)^u|m] ≤ᵐ[P] fun _ ↦ (C₀*η*sqrt (j*u))^u) :
    @CondSmall Ω mΩ P m {ω | (exp 1*C₀)*η*sqrt (j*u) ≤ panelMotion o η W s j ω} (exp (-u)) := by
  let : MeasurableSpace Ω := mΩ
  have hm := (motion_measurable ℱ W hW o hη hj hn).mono (ℱ.le _) le_rfl
  have hb := motion_bounds W o hη hD (s:=s) hj
  have hi := integrable_bounded_rpow (P:=P) hm (fun w ↦ (hb w).1) (.of_forall fun w ↦ (hb w).2) hu.le
  simpa only [CondSmall,mul_assoc] using condExp_moment_tail hm (fun w ↦ (hb w).1)
    (by positivity : 0<C₀*η*sqrt (j*u)) hu hi h

theorem stopped_scalar (ℱ : Filtration ℕ mΩ) {s₀ s j : ℕ} (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n)
    (Y : ℕ → Ω → ℝ) (D : ℕ → Set Ω) (hm : ∀ l<j,Measurable[ℱ (s+l+1)] (Y l))
    (hi : ∀ l<j,Integrable (Y l) P) (hc : ∀ l<j,P[Y l|ℱ (s+l)]=ᵐ[P] 0)
    (hD : ∀ l<j,MeasurableSet[ℱ (s+l)] (D l)) {b u : ℝ} (hb : 0<b) (hu : 0<u)
    (hbound : ∀ l<j,∀ᵐ w ∂P,w∈D l → |Y l w|≤b) :
    let B := {w | b*sqrt (2*j*u)≤∑ l∈Finset.range j,(D l).indicator (Y l) w}
    MeasurableSet[ℱ n] B ∧ CondSmall P (ℱ s₀) B (exp (-u)) := by
  intro B
  let X l := (D l).indicator (Y l)
  have hXm l (hl:l<j) : Measurable[ℱ (s+l+1)] (X l) :=
    (hm l hl).indicator (ℱ.mono (Nat.le_succ _) _ (hD l hl))
  have hXc l (hl:l<j) : P[X l|ℱ (s+l)]=ᵐ[P] 0 :=
    (condExp_indicator (hi l hl) (hD l hl)).trans (by filter_upwards [hc l hl] with w hw;by_cases hh : w∈D l <;> simp [hh,hw])
  have hXb l (hl:l<j) : ∀ᵐ w ∂P,|X l w|≤b := by
    filter_upwards [hbound l hl] with w hw;by_cases hh : w∈D l <;> simp [X,hh,hb.le,hw]
  have h := condExp_azuma_terminal (P:=P) (timeWindow ℱ s)
    (m:=ℱ s₀) (by simpa [timeWindow] using ℱ.mono hs) X hj hb
    (fun l hl ↦ by change Measurable[ℱ (s+(l+1))] (X l);rw [← Nat.add_assoc];exact hXm l hl)
    hXc hXb (r:=b*sqrt (2*j*u)) (by positivity)
  have he : -(b*sqrt (2*j*u))^2/(2*(j:ℝ)*b^2) = -u := by
    rw [mul_pow,sq_sqrt (by positivity)];field_simp
  refine ⟨?_,by rwa [he] at h⟩
  let : MeasurableSpace Ω := ℱ n
  exact measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun l hl ↦
    (hXm l (Finset.mem_range.mp hl)).mono (ℱ.mono (by have := Finset.mem_range.mp hl;omega)) le_rfl))
end LastIterate.OraclePanel
