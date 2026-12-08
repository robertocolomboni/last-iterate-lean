module
public import LastIterate.OraclePanel.Budgets
public import LastIterate.OraclePanel.SelectedNoise
/-! One conditional exceptional set for the full prescribed local
comparison under an actual coupling, not a postulated geometric oracle. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace
variable {Ω T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k r n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ}
    {η : ℝ} {w : Fin k → Ω → H} {g : Ω → RowVector d} {b : Ω → ℝ} {X : ℕ → Ω → Packet d k}
    {U : Ω → T} {κ : Kernel T (Packet d k)} [IsMarkovKernel κ]

theorem assemble (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (hW : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (hD : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    {s J t Q : ℕ} (hJ : 0<J) (hs : s+J≤n) (ht : 0<t) (hQ : 0<Q) (hT : ∀ i:Fin r,2*(t*Q^i.val)≤J)
    {K A u v c Cₛ γ C : ℝ} (hK : 0<K) (hA : 0<A) (hu : 2≤u) (hv : 0≤v) (hγ : 0<γ)
    (hC₁ : 32*floorCoeff K A≤C) (hC₂ : floorCoeff K A+20*K+K^2+1≤C)
    (hsign : OneSidedSignConclusions.{0} c Cₛ γ Q) (hr : Cₛ*((d:ℝ)+k+1)≤r)
    (I : Set Ω) (hI : MeasurableSet[ℱ s] I) (hm : MotionBudget P ℱ W o I s n J η K u)
    (a : Ω → Fin r → ℕ) (ha : Measurable a) (hl : P.map a=Cross.rowLaw Q r t)
    (hi : Indep (ℱ n) (MeasurableSpace.comap a inferInstance) P)
    (Cpl : Coupling P ℱ W o hη n J I w g b X U κ)
    (hf : ∀ i:Fin r,ForecastCompare P ℱ W o hη n (2*(t*Q^i.val)) A) :
    ∃ B : Set Ω,MeasurableSet[ℱ n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P (ℱ s) B (((exp (-u)+r*(2*exp (-u)))+r*(3*exp (-u)))+exp (-(3/4:ℝ)*γ*r)+exp (-c*r)) ∧
      ∀ᵐ ω ∂P,ω∈I → ω∉B → PanelVariation (fun l ↦ value o hη W n l ω) n s J (fun b:Fin r ↦ 2*(t*Q^b.val)) v →
        LocalConclusions F η γ C v u (baseRisk o hη W n s ω) (W n ω) (a ω) (fun i ↦ w i ω) (fun i ↦ W (n-a ω i) ω) := by
  classical
  let T (b:Fin r) := t*Q^b.val
  let j (b:Fin r) := 2*T b
  let itv (b:Fin r) := Finset.Ico (T b) (j b)
  have ht₀ (b) : 0<T b := Nat.mul_pos ht (pow_pos hQ _)
  have hj (b) : 0<j b ∧ j b≤J := ⟨Nat.mul_pos (by decide) (ht₀ b),hT b⟩
  have hitv (b) (l) (he:l∈itv b) : 0<l ∧ l≤J := ⟨(ht₀ b).trans_le (Finset.mem_Ico.mp he).1,
    (Finset.mem_Ico.mp he).2.le.trans (hT b)⟩
  let base := baseRisk o hη W n s
  let δ := η*(v+floorCoeff K A*u)
  have hL : 1≤floorCoeff K A := by unfold floorCoeff;nlinarith only [sq_nonneg K,mul_nonneg hA.le hK.le]
  have hpδ : 0<δ := mul_pos hη (add_pos_of_nonneg_of_pos hv (mul_pos (by linarith only [hL]) (by linarith)))
  obtain ⟨B₀,hm₀,hc₀,hb₀⟩ := budgets ℱ W hW o hη hD hJ hs hK hA hu I hI hm Cpl j hj hf (v:=v)
  have hvalid : ∀ᵐ ω ∂P,∀ i,a ω i∈itv i := uniform_lags_ae hQ ht ha hl
  obtain ⟨B₁,hm₁,hc₁,hb₁⟩ := chosen_noise ℱ W hW o hη hD hs hK hu I hI hm Cpl itv hitv a ha hi hvalid
  let R (l:ℕ) (ω:Ω) := F (W (n-l) ω)
  have hF := obj_meas o
  have hR l : Measurable[ℱ n] (R l) := hF.comp ((hW _ (Nat.sub_le ..)).mono (ℱ.mono (Nat.sub_le ..)) le_rfl)
  have hbase : Measurable[ℱ n] base := hF.comp ((o.feasibleOrbit_measurable hη _).comp
    ((hW _ (by omega : s≤n)).mono (ℱ.mono (by omega)) le_rfl))
  obtain ⟨B₂,hm₂,hc₂,hb₂⟩ := sampled_low_risk (ℱ.mono (by omega : s≤n)) (ℱ.le n)
    ha hi hQ ht hl R hR base hbase hpδ hγ
  let pars (ω:Ω) : Packet d k := (g ω,meanSlacks F w g b ω)
  have hgrad := Cpl.grad
  have hoff := Cpl.offset
  have hold := Cpl.old
  have hmpar : Measurable[ℱ (n-J)] pars := by
    let : MeasurableSpace Ω := ℱ (n-J)
    exact hgrad.prodMk (measurable_pi_iff.mpr (fun i ↦ (hF.comp (hold i)).sub
      (hoff.add ((measurable_subtype_coe.comp (hold i)).inner (𝕜:=ℝ) hgrad))))
  have hdate : ∀ᵐ ω ∂P,∃ t',1≤t' ∧ GeometricSchedule Q t' (a ω) ∧ ∀ i,a ω i≤J := by
    filter_upwards [hvalid] with ω haω
    refine ⟨t,by exact_mod_cast ht,fun i ↦ ?_,fun i ↦ (hitv i _ (haω i)).2⟩
    have he := Finset.mem_Ico.mp (haω i)
    change t*Q^i.val ≤ a ω i ∧ a ω i < 2*(t*Q^i.val) at he
    exact ⟨by exact_mod_cast he.1,by rw [mul_assoc]; exact_mod_cast he.2⟩
  obtain ⟨B₃,hm₃,hc₃,hb₃⟩ := chosen_sign ℱ X U κ hs Cpl.parameter Cpl.adapted Cpl.fresh pars hmpar
    Cpl.means a ha hi hsign hdate (by exact_mod_cast hr)
  let bank := MeasurableSpace.comap a inferInstance
  let : MeasurableSpace Ω := mΩ
  let last := ℱ n ⊔ bank
  let : MeasurableSpace Ω := mΩ
  have hlast : last≤mΩ := sup_le (ℱ.le n) ha.comap_le
  have hB₀ : MeasurableSet[last] B₀ := (show ℱ n ≤ last from le_sup_left) _ hm₀
  have h₀₁ := hc₀.union (hlast _ hB₀) (hlast _ hm₁) hc₁
  have h₀₂ := h₀₁.union (hlast _ (hB₀.union hm₁)) (hlast _ hm₂) hc₂
  have h₀₃ := h₀₂.union (hlast _ ((hB₀.union hm₁).union hm₂)) (hlast _ hm₃) hc₃
  refine ⟨B₀∪B₁∪B₂∪B₃,((hB₀.union hm₁).union hm₂).union hm₃,h₀₃,?_⟩
  filter_upwards [hb₀,hb₁,hb₂,hb₃,hvalid,Cpl.step] with ω hg₀ hg₁ hg₂ hg₃ hω hstep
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
  exact finish_oracle F (fun l ↦ W l ω) (fun l ↦ X l ω) (fun i ↦ w i ω) (g ω) (b ω) hη hγ hv hu hL hC₁ hC₂
    (a ω) (fun i ↦ (hlag i).trans (by omega))
    (fun i l hl' z ↦ hstep hiω _ (by have := hlag i;omega) (by have := hlag i;omega) z)
    (fun i l hl' ↦ (hfl (n-a ω i+l) (by have := hlag i;omega) (by have := hlag i;omega)).1)
    (hfl n (Nat.sub_le ..) le_rfl).1 (fun i ↦ (herr i).1) (fun i ↦ (herr i).2) hcount hsig
end LastIterate.OraclePanel
