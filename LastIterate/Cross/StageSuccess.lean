module

public import LastIterate.Cross.AnchorPath

/-! One measurable exceptional set covers each active first crossing.
Away from it all local panel assertions, forecast variation at EVERY
intermediate time, and the commitment center's two bounds hold together. -/

public section
namespace LastIterate.Cross
open Set Filter Real MeasureTheory ProbabilityTheory Panel Signs Panel.Commit
universe u v
variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d n m r : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def stageOutcome (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (x₀ : H) (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d)
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a)) (hH : Convex ℝ H)
    (m n Q c : ℕ) (L h C γ u v : ℝ) (i s : ℕ) (w : Ω × Bank m n (r+1)) : Prop :=
  let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
  let V a := forecastValue o hη W' n a w
  let J := stageJ n L s
  let B := 4*(exp 1*4380000)*sqrt u
  let q := stageCenter o hη W m n (r+1) L i s w
  let K := stageK m n (r+1) i (stageT n Q (r+1) L s) w
  let points (b : Fin i) : H :=
    ⟨stagePrefix g o hη x₀ W m n Q c L h i s w b,stagePrefix_mem o hη x₀ W hH g hg m n Q c L h i s w b⟩
  (∀ a,s≤a → a≤stageClose n Q (r+1) L s → |V a-V s|≤v) ∧
    supportSlope H (populationRisk μ loss) q≤B/sqrt J ∧ ‖(W' n w:RowVector d)-q‖≤B*η*sqrt J ∧
    LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*V s)
      (W' n w) K points (fun b ↦ W' (n-K b) w)

theorem stage_success (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (hc : IsClosed H) (hD : Bornology.IsBounded H)
    (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d) (hgm : ∀ j,Measurable (g j))
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    {c₀ C γ L z u v h : ℝ} {Q : ℕ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hQ : 0<Q) (hL : 1≤L) (hz : 0≤z) (hzL : z≤L) (hu : 2≤u) (hk : cutoff n Q (r+1) L<n)
    (i : Fin m) (s : ℕ) (hs : s≤n-cutoff n Q (r+1) L) (hr : C*((d:ℝ)+i.val+2)≤(r+1:ℕ))
    (hv : exp 1*(1000000000000*forecastCost (n-s) (stageT n Q (r+1) L s) u z)≤v) :
    let c := n-cutoff n Q (r+1) L
    let P' := P.prod (bankLaw Q m n (r+1))
    let R := actual_stage_run run hQ m (r+1) i.val
    let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let I := stageActive o hη W' n Q (r+1) c L h z i s
    ∃ B : Set (Ω × Bank m n (r+1)), MeasurableSet B ∧
      CondSmall P' (R.filtration s) B ((C*((r+1:ℕ)+1)*exp (-u)+C*exp (-c₀*(r+1:ℕ)))+exp (-u)+exp (-u)) ∧
      ∀ᵐ w ∂P', w∈I → w∉B → stageOutcome o hη W x₀ g hg hH m n Q c L h C γ u v i.val s w := by
  intro c P' R W' I
  let : IsProbabilityMeasure (bankLaw Q m n (r+1)) := bankLaw_probability _ _ _ hQ
  let J := stageJ n L s
  let t := stageT n Q (r+1) L s
  obtain ⟨ht,htJ,hh,_,_,_,_,_,_,_⟩ := stage_dates hQ hL hk hs
  have hn : s+(n-s)=n := by omega
  have hI : MeasurableSet[R.filtration s] I := stageActive_adapted R p o hη (Nat.sub_le ..) Q (r+1) L h z i s
  have hσ := fun w (hw : w∈I) ↦ stageActive_slope o hη W' n Q (r+1) c L h z i s hw
  obtain ⟨D,hd,hpd,hpath⟩ := stage_panel run p o hη hH hc hD g hgm hg (v := v) (h := h)
    hpanel hQ hL hzL hu hk i s hs hr
  let A := I∩{w | exp 1*(1000000000000*forecastCost (n-s) t u z)≤forecastVariation o hη W' n s (n-s-t) w}
  let M := I∩{w | exp 1*4380000*η*sqrt (J*u)≤panelMotion o η W' (n-J) J w}
  have ha : MeasurableSet A := (R.filtration.le _ _ hI).inter (measurableSet_le measurable_const
    (R.forecastVariation_measurable p o hη n (show s+(n-s-t)≤n by omega)))
  have hJ : 0<J := ht.trans_le htJ
  have hJn : J≤n := by change 2*J≤n-s at hh;omega
  have hm : MeasurableSet M := (R.filtration.le _ _ hI).inter (measurableSet_le measurable_const
    ((panelMotion_measurable R o hη hJ (show n-J+J≤n by omega)).mono (R.filtration.le _) le_rfl))
  have hpa : CondSmall P' (R.filtration s) A (exp (-u)) := variation_failure R p o hη ht (by omega) hn hu hz hI hσ
  have hpm : CondSmall P' (R.filtration s) M (exp (-u)) := panel_motion_failure R p o hη hh hn hu
    (by linarith : 0≤L) le_rfl hI (fun w hw ↦ (hσ w hw).trans hzL) hJ le_rfl
  refine ⟨D∪A∪M,(hd.union ha).union hm,(hpd.union hd ha hpa).union (hd.union ha) hm hpm,?_⟩
  filter_upwards [hpath] with w hp
  intro hi hout
  have hA := (not_le.mp (fun (hh : exp 1*(1000000000000*forecastCost (n-s) t u z)≤
    forecastVariation o hη W' n s (n-s-t) w) ↦ hout (.inl (.inr ⟨hi,hh⟩)))).le.trans hv
  have hM := (not_le.mp (fun (hh : exp 1*4380000*η*sqrt (J*u)≤panelMotion o η W' (n-J) J w) ↦ hout (.inr ⟨hi,hh⟩))).le
  obtain ⟨hall,hvar⟩ := stage_variation o hη W' hQ hL hk hs w hA
  obtain ⟨h₁,h₂⟩ := anchor_geometry o hη W' hJ hJn (by positivity : 0≤exp 1*4380000) w hM
  exact ⟨hall,h₁,h₂,hp hi (fun hd ↦ hout (.inl (.inl hd))) hvar⟩

end LastIterate.Cross

