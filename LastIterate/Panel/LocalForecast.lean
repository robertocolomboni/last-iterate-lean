module

public import LastIterate.Panel.LocalBanks

/-! # Calibrating the common floor and the half-window means by the stated forecast variation -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped BigOperators RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d r : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def PanelVariation (V : ℕ → ℝ) (n s J : ℕ) (a : Fin r → ℕ) (v : ℝ) :=
  |V (n-J)-V s| ≤ v ∧ ∀ b,|V (n-a b)-V s| ≤ v

omit mΩ [IsProbabilityMeasure μ] in
theorem forecast_identity (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {n j : ℕ} (hj : j≤n) (ω : Ω) :
    populationRisk μ loss (o.feasibleOrbit hη j (W (n-j) ω)) =
      optimalRisk H μ loss + η*forecastValue o hη W n (n-j) ω := by
  change _ = optimalRisk H μ loss + η*((populationRisk μ loss (o.orbit η hη (W (n-j) ω) (n-(n-j)))-_)/η)
  rw [show n-(n-j)=j by omega]
  change populationRisk μ loss (o.orbit η hη (W (n-j) ω) j) = _
  field_simp; ring

@[expose] def floorConstant (K : ℝ) := 17*K^2+24*K+5

/-- The predictable J-window motion exception and the r fixed half-window
means suffice. The affine plane here is the actual selected tangent;
all variation tests are exactly at J and at the prescribed even lengths. -/
theorem forecast_budgets (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    {s J : ℕ} (hJ : 0<J) (hs : s+J≤n) {K u v : ℝ} (hK : 0<K) (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[run.filtration s] I)
    (hm : MotionOn P (run.filtration s) I o W n J η K u)
    (a : Fin r → ℕ) (ha : ∀ b,0<a b ∧ a b≤J) :
    let V (l:ℕ) := forecastValue o hη W n l
    let base (ω:Ω) := optimalRisk H μ loss + η*V s ω
    let δ := η*(v+floorConstant K*u)
    ∃ A : Finset H, ∃ U : Ω → A, ∃ h : A → Z → RowVector d, Measurable[run.filtration (n-J)] U ∧
      Measurable (Function.uncurry h) ∧ (∀ q y,‖h q y‖≤1 ∧ RelativeSupport H (fun v ↦ loss v y) q.val.val (h q y)) ∧
      ∃ B : Set Ω, MeasurableSet[run.filtration n] B ∧ CondSmall P (run.filtration s) B (exp (-u)+r*(2*exp (-u))) ∧
      ∀ᵐ ω ∂P, ω∈I → ω∉B → PanelVariation (fun l ↦ V l ω) n s J a v →
        (∀ l,n-J ≤ l → l≤n → let M := populationRisk μ loss (U ω).val + ⟪∫ y,h (U ω) y ∂μ,(W l ω:RowVector d)-(U ω).val⟫
          base ω-δ ≤ M ∧ M ≤ populationRisk μ loss (W l ω)) ∧
        ∀ b,∑ l∈Finset.Icc 1 (a b),populationRisk μ loss (W (n-l) ω) ≤ a b*(base ω+δ) := by
  intro V base δ
  obtain ⟨A,pick,h,hpick,hh,hsub,hplane⟩ := selected_tangent_floor p hH hc hD o hη W
  let U (ω:Ω) := pick (o.feasibleOrbit hη J (W (n-J) ω))
  have hU : Measurable[run.filtration (n-J)] U := hpick.comp
    ((o.feasibleOrbit_measurable hη J).comp (run.adapted _ (Nat.sub_le ..)))
  have hhm : Measurable (Function.uncurry h) := measurable_from_prod_countable_right hh
  obtain ⟨B₁,hB₁,hc₁,hmeans⟩ := mean_window_family run p o hη hs hK hu I hI hm a ha
  let B₀ := I∩{ω | K*η*sqrt (J*u) ≤ panelMotion o η W (n-J) J ω}
  have hjn : n-J+J = n := by omega
  have hm₀ : MeasurableSet[run.filtration n] B₀ := (run.filtration.mono (by omega : s≤n) _ hI).inter
    (measurableSet_le measurable_const ((panelMotion_measurable run o hη hJ hjn.le).mono (run.filtration.mono hjn.le) le_rfl))
  have hc₀ : CondSmall P (run.filtration s) B₀ (exp (-u)) := hm _ hJ le_rfl
  refine ⟨A,U,h,hU,hhm,hsub,B₀∪B₁,hm₀.union hB₁,hc₀.union (run.filtration.le _ _ hm₀) (run.filtration.le _ _ hB₁) hc₁,?_⟩
  filter_upwards [hmeans] with ω hav
  intro hi hout hvar
  have hr : panelMotion o η W (n-J) J ω ≤ K*η*sqrt (J*u) := (lt_of_not_ge (fun he ↦ hout (.inl ⟨hi,he⟩))).le
  have hfl := hplane (n-J) J hJ ω K u hK.le (by linarith) hr
  have scale : 0≤η*u := by positivity
  constructor
  · intro l hlo hhi M
    have he : n-J+(l-(n-J))=l := by omega
    have hh' := hfl (l-(n-J)) (by omega)
    dsimp only at hh';rw [he] at hh'
    refine ⟨?_,hh'.2⟩
    apply le_trans _ hh'.1
    rw [forecast_identity o hη W (by omega : J≤n)]
    have hvar' := (abs_le.mp hvar.1).1
    change -v ≤ V (n-J) ω-V s ω at hvar'
    change optimalRisk H μ loss + η*V s ω-η*(v+floorConstant K*u) ≤
      optimalRisk H μ loss + η*V (n-J) ω - (12*K^2+3)*η*u
    have hcL : 12*K^2+3 ≤ floorConstant K := by unfold floorConstant; nlinarith only [sq_nonneg K,hK.le]
    nlinarith only [mul_le_mul_of_nonneg_left hvar' hη.le,mul_le_mul_of_nonneg_right hcL scale]
  · intro b
    apply (hav hi (fun he ↦ hout (.inr he)) b).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [forecast_identity o hη W (by have := ha b; omega : a b≤n)]
    have hh' := (abs_le.mp (hvar.2 b)).2
    change V (n-a b) ω-V s ω ≤ v at hh'
    change optimalRisk H μ loss + η*V (n-a b) ω + (5*K^2+24*K+1)*η*u ≤
      optimalRisk H μ loss + η*V s ω + η*(v+floorConstant K*u)
    have hcL : 5*K^2+24*K+1 ≤ floorConstant K := by unfold floorConstant; nlinarith only [sq_nonneg K]
    nlinarith only [mul_le_mul_of_nonneg_left hh' hη.le,mul_le_mul_of_nonneg_right hcL scale]

end LastIterate.Panel
