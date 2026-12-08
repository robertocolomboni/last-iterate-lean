module

public import LastIterate.Levels.ScaleCount

/-! The geometric scale count applies to actual sample outcomes. A fresh
tracking estimate permits charging only outcomes close to the forecast. -/

public section
namespace LastIterate
open Set Filter Real MeasureTheory ProbabilityTheory Module
open scoped Classical

@[expose] def chargeGroups (n a : ℕ) : Finset ℕ :=
  (visitGroups n).filter (fun j ↦ 16≤j ∧ steepLag j a≤n)

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

@[expose] noncomputable def closeEndpoint (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n j a : ℕ) : Set Ω :=
  {w | ‖(W n w:E)-scaleForecast o hη W n j a w‖ ≤ 16*η*sqrt (steepLag j a)}

theorem charge_close_count [FiniteDimensional ℝ E]
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (W : ℕ → Ω → H)
    (n a p : ℕ) (level z u : ℝ) (hz : 8≤z) (hu : 1≤u) (hub : u≤z*2^p) (w : Ω) :
    ((chargeGroups n a).filter (fun j ↦
      w ∈ steepChargeSet o hη W n j a level z u ∩ closeEndpoint o hη W n j a)).card ≤
        2^(100*(finrank ℝ E+1)*(1+a+p)) := by
  classical
  let s := (chargeGroups n a).filter (fun j ↦
    w ∈ steepChargeSet o hη W n j a level z u ∩ closeEndpoint o hη W n j a)
  by_cases hne : s.Nonempty
  · let F := populationRisk μ loss
    let Fstar := optimalRisk H μ loss
    let S := 160*u*32^a
    let x := (W n w:E)
    let v := fun j ↦ scaleForecast o hη W n j a w
    have hu' : 0<u := by linarith
    have hS : 0<S := by dsimp [S];positivity
    have hg j (hj : j∈s) : j∈visitGroups n ∧ 16≤j ∧ steepLag j a≤n := by
      exact Finset.mem_filter.mp (Finset.mem_filter.mp hj).1
    have hex j (hj : j∈s) : ∃ q y g, SteepWitness H F Fstar η level z (2*u) j q y g ∧
        ‖q-v j‖≤S*η*sqrt j ∧ ‖y-v j‖≤S*η*sqrt j := (Finset.mem_filter.mp hj).2.1
    choose! q y g hw using hex
    obtain ⟨j₀,hj₀⟩ := hne
    have hlev j (hj : j∈s) : F (q j)≤Fstar+η*(level+2) := by
      have hh := (div_le_iff₀ hη).mp (hw j hj).1.forecast_level.2
      linarith only [hh]
    obtain ⟨x₀,hx₀,hlevel,hproj⟩ := o.exists_sublevel_projection x (Fstar+η*(level+2))
      ⟨q j₀,(hw j₀ hj₀).1.q_mem,hlev _ hj₀⟩
    refine directional_lag_count (H := H) (F := F) (Fstar := Fstar) (level := level) hη
      (by linarith : 0<z) hu hub s (fun j hj ↦ (hg j hj).1)
      (fun j hj ↦ by have := (hg j hj).2.1;omega) x₀ y g ?_
    intro j hj
    have hclose : ‖x-v j‖≤16*η*sqrt (steepLag j a) := (Finset.mem_filter.mp hj).2.2
    rw [sqrt_steepLag] at hclose
    have hpow : (16:ℝ)^a≤32^a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
    have hb : 16*(16:ℝ)^a ≤ S := by
      dsimp [S]
      nlinarith only [hpow,mul_le_mul_of_nonneg_right hu (show 0≤(32:ℝ)^a by positivity),show 0≤(32:ℝ)^a by positivity]
    have hxv : ‖x-v j‖≤S*η*sqrt j := by
      nlinarith only [hclose,mul_le_mul_of_nonneg_right hb (mul_nonneg hη.le (sqrt_nonneg j))]
    obtain ⟨hh,hq,hy⟩ := hw j hj
    have hq' := norm_sub_le_norm_sub_add_norm_sub x (v j) (q j)
    rw [norm_sub_rev (v j)] at hq'
    have hy' := norm_sub_le_norm_sub_add_norm_sub (y j) (v j) x
    rw [norm_sub_rev (v j)] at hy'
    exact hh.direction_witness hη (by have := (hg j hj).2.1;omega) hz hu' (by linarith only [hq',hq,hxv])
      (by linarith only [hy',hy,hxv]) hx₀ hlevel (hproj (q j) hh.q_mem (hlev _ hj))
  · change s.card≤_
    simp [Finset.not_nonempty_iff_eq_empty.mp hne]

variable [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem FiniteSampleRun.closeEndpoint_measurable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (j a : ℕ) :
    MeasurableSet (closeEndpoint o hη W n j a) := by
  have hW i (hi : i≤n) := (run.adapted i hi).mono (run.filtration.le i) le_rfl
  have hf : Measurable (scaleForecast o hη W n j a) := measurable_subtype_coe.comp
    ((o.feasibleOrbit_measurable hη (steepLag j a)).comp (hW (n-steepLag j a) (Nat.sub_le ..)))
  exact measurableSet_le (((measurable_subtype_coe.comp (hW n le_rfl)).sub hf).norm) measurable_const

/-- At the start of each eligible lag interval the conditional probability
of the endpoint-closeness event is at least three quarters. -/
theorem FiniteSampleRun.closeEndpoint_conditional
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {j a : ℕ} (hj : 0<j) (hn : steepLag j a≤n)
    : (fun _ : Ω ↦ (3/4:ℝ)) ≤ᵐ[P]
      P[(closeEndpoint o hη W n j a).indicator (fun _ ↦ (1:ℝ)) |
        run.filtration (n-steepLag j a)] := by
  let k := steepLag j a
  let s := n-k
  let D := closeEndpoint o hη W n j a
  let T := trackingEvent o hη W s k 16
  have hk : 0<k := Nat.mul_pos (by positivity) hj
  have hsk : s+k=n := Nat.sub_add_cancel hn
  have ht := run.tracking_fixed_window p o hη (by norm_num : (4:ℝ)≤16) hk hsk.le
  have he : exp (-(9/512:ℝ)*16^2) ≤ 1/4 := by
    rw [show -(9/512:ℝ)*16^2 = -(9/2) by norm_num,exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr (by linarith [add_one_le_exp (9/2)])
  have hsub : Dᶜ ⊆ T := by
    intro w hw
    change ¬ ‖(W n w:E)-scaleForecast o hη W n j a w‖≤16*η*sqrt k at hw
    refine ⟨k,le_rfl,?_⟩
    rw [hsk]
    exact (lt_of_not_ge hw).le
  have hD : MeasurableSet D := run.closeEndpoint_measurable o hη j a
  have hT : MeasurableSet T := run.trackingEvent_measurable o hη 16 hsk.le
  let U := D.indicator (fun _ ↦ (1:ℝ))
  let V := T.indicator (fun _ ↦ (1:ℝ))
  have hdom : ((fun _ : Ω ↦ (1:ℝ)) - V) ≤ᵐ[P] U := by
    apply Filter.Eventually.of_forall
    intro w
    by_cases hd : w∈D
    · by_cases h : w∈T <;> simp [U,V,hd,h]
    · have ht' : w∈T := hsub hd
      simp [U,V,hd,ht']
  have hVi : Integrable V P := (integrable_const _).indicator hT
  have hUi : Integrable U P := (integrable_const _).indicator hD
  have hmono := condExp_mono (m := run.filtration s) ((integrable_const _).sub hVi) hUi hdom
  have hsub' := condExp_sub (integrable_const (1:ℝ) (μ := P)) hVi (run.filtration s)
  rw [condExp_const (run.filtration.le s)] at hsub'
  change (fun _ : Ω ↦ (3/4:ℝ)) ≤ᵐ[P] P[U | run.filtration s]
  filter_upwards [hmono,hsub',ht] with w hw hsubw htw
  change _ = 1 - P[V | run.filtration s] w at hsubw
  change P[V | run.filtration s] w ≤ _ at htw
  linarith only [hw,hsubw,htw,he]

theorem FiniteSampleRun.charge_close_comparison
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {j a : ℕ} (hj : 0<j) (hn : steepLag j a≤n)
    {I : Set Ω} (hI : MeasurableSet[run.filtration (n-steepLag j a)] I) :
    (3/4)*P.real I ≤ P.real (I ∩ closeEndpoint o hη W n j a) := by
  have ht := run.closeEndpoint_conditional p o hη hj hn
  have hD := run.closeEndpoint_measurable (j := j) (a := a) o hη
  have h := setIntegral_mono_ae (s := I) (integrable_const (3/4:ℝ) (μ := P)).integrableOn
    integrable_condExp.integrableOn ht
  rw [setIntegral_condExp (run.filtration.le _) ((integrable_const _).indicator hD) hI,
    integral_indicator hD] at h
  simpa [Measure.restrict_restrict hD,mul_comm,inter_comm] using h

/-- The count of lag groups is integrated only after its horizon-free
pointwise bound has been proved. -/
theorem FiniteSampleRun.sum_steep_charge [FiniteDimensional ℝ E]
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    (a b : ℕ) (level z u : ℝ) (hz : 8≤z) (hu : 64≤u) (hub : u≤z*2^b) :
    let J := chargeGroups n a
    let I := fun j ↦ steepChargeSet o hη W n j a level z u
    let A := fun j ↦ {w | u≤scaleRandomEntry o hη W n j a w}
    ∑ j ∈ J, P.real (I j ∩ A j) ≤ exp (-(9/131072)*(u*2^(a-1))^2) *
      (2*(2:ℝ)^(100*(finrank ℝ E+1)*(1+a+b))) := by
  classical
  intro J I A
  let D := fun j ↦ closeEndpoint o hη W n j a
  let Y := fun j ↦ (I j∩D j).indicator (fun _ ↦ (1:ℝ))
  let C : ℝ := 2^(100*(finrank ℝ E+1)*(1+a+b))
  let q := exp (-(9/131072)*(u*2^(a-1))^2)
  have hg j (hj : j∈J) : 16≤j ∧ steepLag j a≤n := (Finset.mem_filter.mp hj).2
  have hI j : MeasurableSet[run.filtration (n-steepLag j a)] (I j) :=
    run.witness_event_adapted o hη hdiam j a level z u
  have hYset j : MeasurableSet (I j∩D j) := (run.filtration.le _ _ (hI j)).inter (run.closeEndpoint_measurable o hη j a)
  have hpred j (hj : j∈J) := run.charge_close_comparison p o hη
    (show 0<j by have := (hg j hj).1;omega) (hg j hj).2 (hI j)
  have hYi j : Integrable (Y j) P := (integrable_const _).indicator (hYset j)
  have hInt j : (∫ w, Y j w ∂P) = P.real (I j∩D j) := by simp [Y,integral_indicator (hYset j)]
  have hcount w : ∑ j∈J, Y j w ≤ C := by
    have hh := charge_close_count o hη W n a b level z u hz (by linarith) hub w
    have he : ∑ j∈J, Y j w = ((J.filter (fun j ↦ w∈I j∩D j)).card:ℝ) := by
      simp [Y,Set.indicator,Finset.sum_boole]
    rw [he]
    dsimp only [C,J,I,D]
    exact_mod_cast hh
  have hh := integral_mono_ae (integrable_finsetSum' J (fun j _ ↦ hYi j)) (integrable_const C)
    (Filter.Eventually.of_forall (fun w ↦ by simpa [Finset.sum_apply] using hcount w))
  simp only [Finset.sum_apply] at hh
  rw [integral_finsetSum J (fun j (_ : j∈J) ↦ hYi j),integral_const,probReal_univ,one_smul] at hh
  simp only [hInt] at hh
  have hsum : ∑ j∈J, P.real (I j) ≤ 2*C := by
    have hle := Finset.sum_le_sum (s := J) (f := fun j ↦ P.real (I j))
      (g := fun j ↦ 2*P.real (I j∩D j)) (fun j hj ↦ by
        linarith only [hpred j hj,show 0≤P.real (I j∩D j) from measureReal_nonneg])
    rw [← Finset.mul_sum] at hle
    linarith only [hle,hh]
  have hterm j (hj : j∈J) : P.real (I j∩A j) ≤ q*P.real (I j) :=
    run.steep_charge p o hη hdiam (hg j hj).1 (hg j hj).2 level z u hu
  refine (Finset.sum_le_sum (s := J) hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum (exp_pos _).le

end LastIterate
