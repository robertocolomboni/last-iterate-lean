module
public import LastIterate.OraclePanel.FixedSpec
/-! Lower the whole-window affine plane and upper-bound the actual
half-window means with the same variation allowance. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace
variable {Ω T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {d k r n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ}
    {η : ℝ} {w : Fin k → Ω → H} {g : Ω → RowVector d} {b : Ω → ℝ} {X : ℕ → Ω → Packet d k}
    {U : Ω → T} {κ : Kernel T (Packet d k)}

theorem budgets (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (hW : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (hD : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    {s J : ℕ} (hJ : 0<J) (hs : s+J≤n) {K A u v : ℝ} (hK : 0<K) (hA : 0<A) (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[ℱ s] I) (hm : MotionBudget P ℱ W o I s n J η K u)
    (Cpl : Coupling P ℱ W o hη n J I w g b X U κ)
    (j : Fin r → ℕ) (hj : ∀ i,0<j i ∧ j i≤J)
    (hf : ∀ i,ForecastCompare P ℱ W o hη n (j i) A) :
    let base := baseRisk o hη W n s
    let δ := η*(v+floorCoeff K A*u)
    ∃ B : Set Ω,MeasurableSet[ℱ n] B ∧ CondSmall P (ℱ s) B (exp (-u)+r*(2*exp (-u))) ∧
      ∀ᵐ ω ∂P,ω∈I → ω∉B → PanelVariation (fun l ↦ value o hη W n l ω) n s J j v →
        (∀ l,n-J≤l → l≤n → base ω-δ≤b ω+⟪(W l ω:RowVector d),g ω⟫ ∧ b ω+⟪(W l ω:RowVector d),g ω⟫≤F (W l ω)) ∧
        ∀ i,∑ l∈Finset.Icc 1 (j i),F (W (n-l) ω)≤j i*(base ω+δ) := by
  classical
  intro base δ
  have hcut (i : Fin r) : ∃ B : Set Ω,MeasurableSet[ℱ n] B ∧ CondSmall P (ℱ s) B (2*exp (-u)) ∧
      ∀ᵐ ω ∂P,ω∈I → ω∉B → ∑ l∈Finset.Icc 1 (j i),F (W (n-l) ω)≤
        j i*(F (o.feasibleOrbit hη (j i) (W (n-j i) ω))+(5*K^2+8*A*K+1)*η*u) := by
    obtain ⟨ξ,h₁,h₂,h₃,h₄⟩ := hf i
    have hl := hj i
    obtain ⟨B,hmB,hc,hg⟩ := forecast_window ℱ W hW o hη hD (by omega : s≤n-j i) hl.1
      (by omega : n-j i+j i≤n) hK hA hu I hI (hm (j i) hl.1 hl.2) ξ h₁ h₂ h₃ h₄
    refine ⟨B,hmB,hc,?_⟩
    filter_upwards [hg] with ω hω
    intro hI hB
    rw [reverse_suffix_sum (fun a ↦ F (W a ω)) (by omega : j i≤n)]
    exact hω hI hB
  choose D hD' hcD hgD using hcut
  let B₁ := ⋃ i∈(Finset.univ : Finset (Fin r)),D i
  have hm₁ : MeasurableSet[ℱ n] B₁ := Finset.univ.measurableSet_biUnion (fun i _ ↦ hD' i)
  have hc₁ : CondSmall P (ℱ s) B₁ (r*(2*exp (-u))) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      CondSmall.finUnion Finset.univ D (fun _ ↦ 2*exp (-u)) (fun i _ ↦ ℱ.le n _ (hD' i)) (fun i _ ↦ hcD i)
  let B₀ := I∩{ω | K*η*sqrt (J*u)≤panelMotion o η W (n-J) J ω}
  have hjn : n-J+J=n := by omega
  have hm₀ : MeasurableSet[ℱ n] B₀ := (ℱ.mono (by omega : s≤n) _ hI).inter
    (measurableSet_le measurable_const ((motion_measurable ℱ W hW o hη hJ hjn.le).mono (ℱ.mono hjn.le) le_rfl))
  have hc₀ : CondSmall P (ℱ s) B₀ (exp (-u)) := hm J hJ le_rfl
  refine ⟨B₀∪B₁,hm₀.union hm₁,hc₀.union (ℱ.le n _ hm₀) (ℱ.le n _ hm₁) hc₁,?_⟩
  filter_upwards [ae_all_iff.mpr hgD,Cpl.plane] with ω hg hpl
  intro hi hout hvar
  have hr : panelMotion o η W (n-J) J ω≤K*η*sqrt (J*u) := (lt_of_not_ge (fun he ↦ hout (.inl ⟨hi,he⟩))).le
  have hfl := panel_tangent_floor o hη W (n-J) hJ ω (by linarith : 1≤u) hK.le hr
    (fun x ↦ b ω+⟪x,g ω⟫) (fun _ hx ↦ (hpl hi _ hx).2)
  have hscale : 0≤η*u := by positivity
  constructor
  · intro l hlo hhi
    refine ⟨?_,(hpl hi _ (W l ω).2).1⟩
    have hh := hfl (l-(n-J)) (by omega)
    rw [show n-J+(l-(n-J))=l by omega] at hh
    apply le_trans _ hh
    rw [value_window o hη W (by omega : J≤n)]
    have hh' := (abs_le.mp hvar.1).1
    have hL : 12*K^2+3≤floorCoeff K A := by unfold floorCoeff;nlinarith only [sq_nonneg K,mul_nonneg hA.le hK.le]
    change baseRisk o hη W n s ω-η*(v+floorCoeff K A*u)≤_
    rw [←value_units]
    nlinarith only [mul_le_mul_of_nonneg_left hh' hη.le,mul_le_mul_of_nonneg_right hL hscale]
  · intro i
    apply (hg i hi (fun he ↦ hout (.inr (by simp only [B₁,Set.mem_iUnion,Finset.mem_univ,exists_prop];exact ⟨i,trivial,he⟩)))).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [value_window o hη W (by have := hj i;omega : j i≤n)]
    have hh' := (abs_le.mp (hvar.2 i)).2
    have hL : 5*K^2+8*A*K+1≤floorCoeff K A := by unfold floorCoeff;nlinarith only [sq_nonneg K]
    change _≤baseRisk o hη W n s ω+η*(v+floorCoeff K A*u)
    rw [←value_units]
    nlinarith only [mul_le_mul_of_nonneg_left hh' hη.le,mul_le_mul_of_nonneg_right hL hscale]
end LastIterate.OraclePanel
