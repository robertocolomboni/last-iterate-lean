module
public import LastIterate.Refinement.SignedDrift
public import LastIterate.Refinement.GridCancellation
public import LastIterate.Refinement.IndependentRecords
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
  {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ} {n : ℕ}
  {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def runVelocity (η : ℝ) (W : ℕ → Ω → H) (i : ℕ) (w : Ω) : Euc d :=
  η⁻¹ • ((W i w:Euc d)-W (i+1) w)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem velocity_bound (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η) (i : Fin n) :
    ∀ᵐ w ∂P,‖runVelocity η W i.val w‖ ≤ 1 := by
  filter_upwards [run.steps] with w h
  have hm := h.motion hη.le (by norm_num) i.isLt (W i.val w).2
  simp only [mul_one] at hm
  rw [runVelocity,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hη.le),norm_sub_rev,← div_eq_inv_mul,div_le_one hη]
  exact hm

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem velocity_observed (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (i : Fin n) :
    Measurable[run.filtration (i.val+1)] (runVelocity η W i.val) := by
  have hW := measurable_subtype_coe.comp ((run.adapted _ i.isLt.le).mono (run.filtration.mono (Nat.le_succ i.val)) le_rfl)
  have hU := measurable_subtype_coe.comp (run.adapted _ i.isLt)
  exact (hW.sub hU).const_smul η⁻¹

omit [IsProbabilityMeasure μ] in
theorem velocity_memLp (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η) (i : Fin n) :
    MemLp (runVelocity η W i.val) 2 P :=
  MemLp.of_bound (((velocity_observed run i).mono (run.filtration.le _) le_rfl).aestronglyMeasurable) 1 (velocity_bound run hη i)

theorem empirical_support {η : ℝ} (hη : 0<η) {x x' u : Euc d} {f : Euc d → ℝ}
    (hstep : 2*η*(f x-f u) ≤ ‖x-u‖^2-‖x'-u‖^2+η^2) :
    ⟪u-x,η⁻¹ • (x-x')⟫ ≤ η/2-(f x-f u) := by
  have he := norm_sub_sq_real (x-u) (x-x')
  rw [show (x-u)-(x-x')=x'-u by abel] at he
  rw [real_inner_smul_right,show u-x=-(x-u) by abel,inner_neg_left,← div_eq_inv_mul,div_le_iff₀ hη]
  nlinarith only [he,hstep,sq_nonneg ‖x-x'‖]

theorem fixed_mean_support (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (i : Fin n) (u : H) :
    ∀ᵐ w ∂P, populationRisk μ loss (W i.val w)+⟪P[runVelocity η W i.val | run.filtration i.val] w,(u:Euc d)-W i.val w⟫-η/2≤populationRisk μ loss u := by
  let G := run.filtration i.val
  let := mΩ
  let C w := (u:Euc d)-W i.val w
  let D w := populationRisk μ loss (W i.val w)-populationRisk μ loss u
  let B w := loss (W i.val w) (z i.val w)-loss u (z i.val w)
  let V := runVelocity η W i.val
  have hm : G≤mΩ := run.filtration.le _
  have hW : Measurable[G] (W i.val) := run.adapted _ i.isLt.le
  have hCm : Measurable[G] C := measurable_const.sub (measurable_subtype_coe.comp hW)
  have hdist : ∀ᵐ w ∂P,‖(W i.val w:Euc d)-u‖ ≤ i.val*η+‖(x₀:Euc d)-u‖ := by
    filter_upwards [run.steps,run.initial] with w h h₀
    have hh := h.from_start hη.le (by norm_num) (fun j _ ↦ (W j w).2) i.isLt.le
    rw [h₀,mul_one] at hh
    exact (norm_sub_le_norm_sub_add_norm_sub _ (x₀:Euc d) _).trans (add_le_add_left hh _)
  have hC : MemLp C 2 P := MemLp.of_bound ((hCm.mono hm le_rfl).aestronglyMeasurable) _
    (hdist.mono fun w hw ↦ by rwa [show ‖C w‖=‖(W i.val w:Euc d)-u‖ from norm_sub_rev ..])
  have hv := velocity_memLp run hη i
  have hN := p.predictable_comparison_centered (by norm_num) hm (W i.val) (fun _ ↦ u) hW measurable_const (run.observed i)
    (run.fresh_indep i) (run.law i) hdist
  change Integrable (D-B) P ∧ P[D-B | G]=ᵐ[P] 0 at hN
  have hRm := (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith (by norm_num)).continuousOn).measurable
  have hDm : Measurable[G] D := (hRm.comp hW).sub_const _
  have hDi : Integrable D P := (integrable_const (i.val*η+‖(x₀:Euc d)-u‖)).mono' ((hDm.mono hm le_rfl).aestronglyMeasurable)
    (hdist.mono fun w hw ↦ (show ‖D w‖≤‖(W i.val w:Euc d)-u‖ by simpa [D] using p.abs_risk_sub_le (W i.val w).2 u.2).trans hw)
  let A w := ⟪C w,V w⟫
  let R w := η/2-D w
  have hAi : Integrable A P := signed_inner_integrable hC hv
  have hRi : Integrable R P := (integrable_const _).sub hDi
  have hRm' : Measurable[G] R := measurable_const.sub hDm
  have hpt : A≤ᵐ[P] R+(D-B) := by
    filter_upwards [run.steps] with w hh
    have hs := hh i.val i.isLt u u.2
    simp only [one_pow,mul_one] at hs
    have he := empirical_support hη (f:=fun x ↦ loss x (z i.val w)) (x':=(W (i.val+1) w:Euc d)) hs
    change A w ≤ η/2-D w+(D w-B w)
    change A w ≤η/2-B w at he
    linarith only [he]
  have hpull : P[A | G] =ᵐ[P] fun w ↦ ⟪C w,P[V | G] w⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hCm.stronglyMeasurable hAi (hv.integrable (by norm_num))
  have hpass := condExp_of_stronglyMeasurable hm hRm'.stronglyMeasurable hRi
  filter_upwards [condExp_mono (m:=G) hAi (hRi.add hN.1) hpt,hpull,condExp_add hRi hN.1 G,hN.2] with w hw h₁ h₂ h₃
  rw [h₁,h₂,Pi.add_apply,hpass,h₃,Pi.zero_apply,add_zero] at hw
  change ⟪C w,P[V | G] w⟫ ≤ η/2-(populationRisk μ loss (W i.val w)-populationRisk μ loss u) at hw
  rw [real_inner_comm] at hw
  change populationRisk μ loss (W i.val w)+⟪P[V | G] w,C w⟫-η/2 ≤ _
  linarith only [hw]

theorem simultaneous_mean_support (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (i : Fin n) :
    ∀ᵐ w ∂P,∀ u : H, populationRisk μ loss (W i.val w)+⟪P[runVelocity η W i.val | run.filtration i.val] w,(u:Euc d)-W i.val w⟫-η/2≤populationRisk μ loss u := by
  obtain ⟨D,hD,hden⟩ := TopologicalSpace.exists_countable_dense H
  have := hD.to_subtype
  have htests := ae_all_iff.mpr (fun u : D ↦ fixed_mean_support run p hη i u.val)
  filter_upwards [htests] with w hw
  intro u
  by_contra! hbad
  let A : Set H := {u | populationRisk μ loss u < populationRisk μ loss (W i.val w)+⟪P[runVelocity η W i.val | run.filtration i.val] w,(u:Euc d)-W i.val w⟫-η/2}
  have hopen : IsOpen A :=
    isOpen_lt (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith (by norm_num)).continuousOn)
      ((continuous_const.add ((innerSL ℝ _).continuous.comp (continuous_subtype_val.sub continuous_const))).sub continuous_const)
  obtain ⟨v,hv,hbad'⟩ := hden.exists_mem_open hopen ⟨u,hbad⟩
  exact (hw ⟨v,hv⟩).not_gt hbad'

theorem augmented_mean_support (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (i : Fin n) (records : ℕ → MeasurableSpace Ω)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,records s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P) :
    let K := revealedHistory (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) records i.val
    P[runVelocity η W i.val | K]=ᵐ[P] P[runVelocity η W i.val | run.filtration (mΩ:=mΩ) i.val] ∧
    ∀ᵐ w ∂P,‖runVelocity η W i.val w‖≤1 ∧ ∀ u : H,
      populationRisk μ loss (W i.val w)+⟪P[runVelocity η W i.val | K] w,(u:Euc d)-W i.val w⟫-η/2≤populationRisk μ loss u := by
  intro K
  let := mΩ
  have he := revealed_update_expectation run.filtration records hU hr i.isLt.le hind
    (((velocity_observed run i).mono (run.filtration.mono i.isLt) le_rfl).stronglyMeasurable)
    ((velocity_memLp run hη i).integrable (by norm_num))
  exact ⟨he,by filter_upwards [he,velocity_bound run hη i,simultaneous_mean_support run p hη i] with w hw hb hs; rw [hw]; exact ⟨hb,hs⟩⟩
end LastIterate.Refinement
