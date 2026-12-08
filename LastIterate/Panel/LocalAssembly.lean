module

public import LastIterate.Panel.LocalForecast
public import LastIterate.Panel.LocalFinish

/-! # Fixed-window conditional panel on the actual experiment and the independent row -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped BigOperators RealInnerProductSpace
universe u
variable {Ω : Type*} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d r k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- Assembly before the universal numerical constants are enlarged. The
only masked deviation input is the original motion cutoff itself. Every
exception is measurable at terminal time in the experiment plus the row. -/
theorem local_assemble (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    {s J t Q : ℕ} (hJ : 0<J) (hs : s+J≤n) (ht : 0<t) (hQ : 0<Q) (hT : ∀ b:Fin r,2*(t*Q^b.val)≤J)
    {K u v c A γ C : ℝ} (hK : 0<K) (hu : 2≤u) (hv : 0≤v) (hγ : 0<γ)
    (hC₁ : 32*floorConstant K ≤ C) (hC₂ : floorConstant K+20*K+K^2+1 ≤ C)
    (hsign : OneSidedSignConclusions.{u} c A γ Q) (hr : A*((d:ℝ)+k+1) ≤ r)
    (I : Set Ω) (hI : MeasurableSet[run.filtration s] I)
    (hm : MotionOn P (run.filtration s) I o W n J η K u)
    (a : Ω → Fin r → ℕ) (ha : Measurable a) (hl : P.map a = Cross.rowLaw Q r t)
    (hind : Indep (MeasurableSpace.comap a inferInstance) (seed.field ⊔ ⨆ i:Fin n,mZ.comap (z i.val)) P)
    (w : Fin k → Ω → H) (hw : ∀ i, Measurable[run.filtration (n-J)] (w i)) :
    let V (l:ℕ) := forecastValue o hη W n l
    ∃ B : Set Ω, MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P (run.filtration s) B
        (((exp (-u)+r*(2*exp (-u)))+r*(6*exp (-u)))+exp (-(3/4:ℝ)*γ*r)+exp (-c*r)) ∧
      ∀ᵐ ω ∂P, ω∈I → ω∉B → PanelVariation (fun l ↦ V l ω) n s J (fun b:Fin r ↦ 2*(t*Q^b.val)) v →
        LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*V s ω)
          (W n ω) (a ω) (fun i ↦ w i ω) (fun b ↦ W (n-a ω b) ω) := by
  classical
  intro V
  let T (b:Fin r) := t*Q^b.val
  let j (b:Fin r) := 2*T b
  let itv (b:Fin r) := Finset.Ico (T b) (j b)
  have ht₀ (b) : 0<T b := Nat.mul_pos ht (pow_pos hQ _)
  have hj (b) : 0<j b ∧ j b≤J := ⟨Nat.mul_pos (by decide) (ht₀ b),hT b⟩
  have hitv (b) (l) (he:l∈itv b) : 0<l ∧ l≤J := ⟨(ht₀ b).trans_le (Finset.mem_Ico.mp he).1,
    (Finset.mem_Ico.mp he).2.le.trans (hT b)⟩
  let F := populationRisk μ loss
  let base (ω:Ω) := optimalRisk H μ loss + η*V s ω
  let δ := η*(v+floorConstant K*u)
  have hL : 1≤floorConstant K := by unfold floorConstant; nlinarith only [sq_nonneg K,hK.le]
  have hpδ : 0<δ := mul_pos hη (add_pos_of_nonneg_of_pos hv (mul_pos (by linarith only [hL]) (by linarith)))
  obtain ⟨anchors,U,h,hU,hme,hsub,B₀,hm₀,hc₀,hb₀⟩ := forecast_budgets run p o hη hH hc hD hJ hs hK hu I hI hm j hj (v:=v)
  have hvalid : ∀ᵐ ω ∂P,∀ b,a ω b∈itv b := uniform_lags_ae hQ ht ha hl
  have hi := indep_of_indep_of_le hind.symm (end_field_le run) le_rfl
  obtain ⟨B₁,hm₁,hc₁,hb₁⟩ := slope_window_family run o hη hs hK hu I hI hm U hU h hme
    (fun q y ↦ (hsub q y).1) itv hitv a ha hi hvalid
  let R (l:ℕ) (ω:Ω) := F (W (n-l) ω)
  have hF : Measurable (fun x:H ↦ F x) := p.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hR l : Measurable[run.filtration n] (R l) := hF.comp
    ((run.adapted _ (Nat.sub_le ..)).mono (run.filtration.mono (Nat.sub_le ..)) le_rfl)
  have hbase : Measurable[run.filtration n] base := measurable_const.add (measurable_const.mul
    ((run.forecastValue_adapted p o hη (by omega : s≤n) n).mono (run.filtration.mono (by omega)) le_rfl))
  obtain ⟨B₂,hm₂,hc₂,hb₂⟩ := sampled_low_risk (run.filtration.mono (by omega : s≤n)) (run.filtration.le n)
    ha hi hQ ht hl R hR base hbase hpδ hγ
  let Par := anchors × (Fin k → H)
  let par (ω:Ω) : Par := (U ω,fun i ↦ w i ω)
  let anc (q:Par) := q.1.val
  let pts (i:Fin k) (q:Par) := q.2 i
  let hh (q:Par) := h q.1
  have hmpar : Measurable[run.filtration (n-J)] par := by
    let : MeasurableSpace Ω := run.filtration (n-J)
    exact hU.prodMk (measurable_pi_iff.mpr hw)
  have hanc : Measurable anc := measurable_subtype_coe.comp measurable_fst
  have hpts i : Measurable (pts i) := (measurable_pi_apply i).comp measurable_snd
  have hmh : Measurable (Function.uncurry hh) := hme.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hh₁ (q:Par) y : ‖hh q y‖≤1 := (hsub q.1 y).1
  let Y := panelScore μ loss anc pts hh
  have hdate : ∀ᵐ ω ∂P,∃ t',1≤t' ∧ GeometricSchedule Q t' (a ω) ∧ ∀ i,a ω i≤J := by
    filter_upwards [hvalid] with ω haω
    refine ⟨t,by exact_mod_cast ht,fun i ↦ ?_,fun i ↦ (hitv i _ (haω i)).2⟩
    have he := Finset.mem_Ico.mp (haω i)
    change t*Q^i.val ≤ a ω i ∧ a ω i < 2*(t*Q^i.val) at he
    exact ⟨by exact_mod_cast he.1,by rw [mul_assoc]; exact_mod_cast he.2⟩
  obtain ⟨B₃,hm₃,hc₃,hb₃⟩ := sampled_suffix_signs run hsign hs ha hind hdate par hmpar Y
    (measurable_panelScore p hanc hpts hmh) (panelScore_norm_bound p anc pts hh hh₁)
    (panelScore_centered p hanc hpts hmh hh₁) (by exact_mod_cast hr)
  let bank := MeasurableSpace.comap a inferInstance
  let : MeasurableSpace Ω := mΩ
  let last := run.filtration n ⊔ bank
  let : MeasurableSpace Ω := mΩ
  have hlast : last≤mΩ := sup_le (run.filtration.le n) ha.comap_le
  have hB₀ : MeasurableSet[last] B₀ := (show run.filtration n ≤ last from le_sup_left) _ hm₀
  have h₀₁ := hc₀.union (hlast _ hB₀) (hlast _ hm₁) hc₁
  have h₀₂ := h₀₁.union (hlast _ (hB₀.union hm₁)) (hlast _ hm₂) hc₂
  have h₀₃ := h₀₂.union (hlast _ ((hB₀.union hm₁).union hm₂)) (hlast _ hm₃) hc₃
  refine ⟨B₀∪B₁∪B₂∪B₃,((hB₀.union hm₁).union hm₂).union hm₃,h₀₃,?_⟩
  filter_upwards [hb₀,hb₁,hb₂,hb₃,hvalid,run.steps] with ω hg₀ hg₁ hg₂ hg₃ hω hstep
  intro hiω hout hvar
  obtain ⟨hfl,havg⟩ := hg₀ hiω (fun he ↦ hout (.inl (.inl (.inl he)))) hvar
  have herr := hg₁ hiω (fun he ↦ hout (.inl (.inl (.inr he))))
  have hcount := hg₂ (fun he ↦ hout (.inl (.inr he))) (fun b l hl ↦ by
    obtain ⟨_,hl'⟩ := Finset.mem_Icc.mp hl
    have hj' := (hj b).2
    change l≤j b at hl'
    exact ((hfl (n-l) (by omega) (Nat.sub_le ..)).1).trans (hfl (n-l) (by omega) (Nat.sub_le ..)).2) havg
  have hsig := hg₃ (fun he ↦ hout (.inr he))
  have hlag b := (hitv b _ (hω b)).2
  exact finish_local_path p (fun l ↦ z l ω) hη hγ hv hu hL hC₁ hC₂ hstep
    (a ω) (fun b ↦ (hlag b).trans (by omega)) (par ω) anc pts hh hh₁ (fun q y ↦ (hsub q.1 y).2)
    (fun b l hl ↦ (hfl (n-a ω b+l) (by have := hlag b; omega) (by have := hlag b; omega)).1)
    (hfl n (Nat.sub_le ..) le_rfl).1 (fun b ↦ (herr b).1) (fun b ↦ (abs_le.mp (herr b).2).1) hcount hsig

end LastIterate.Panel
