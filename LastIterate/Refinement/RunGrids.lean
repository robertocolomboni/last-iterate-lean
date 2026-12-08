module
public import LastIterate.Refinement.MeanSupport
public import LastIterate.Refinement.TerminalReplacement
/-! Specialize the stopped-grid cancellation to the actual normalized
finite-sample learner and its progressively revealed filtration. -/
public section
namespace LastIterate.Refinement
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
  {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ} {n : ℕ}
  {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] def recordFiltration (F : Filtration ℕ mΩ) (rec : ℕ → MeasurableSpace Ω)
    (hrec : ∀ s,rec s≤mΩ) : Filtration ℕ mΩ where
  seq := revealedHistory F rec
  mono' := by intro s t hst; apply sup_le_sup (F.mono hst); exact iSup_mono fun i ↦ iSup_le fun hi ↦ le_iSup_of_le (hi.trans hst) le_rfl
  le' i := sup_le (F.le i) (iSup_le fun j ↦ iSup_le fun _ ↦ hrec j)

@[expose] noncomputable def scaledPath (η : ℝ) (W : ℕ → Ω → H) (i : ℕ) (w : Ω) : Euc d := η⁻¹ • (W i w:Euc d)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem scaledPath_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (rec : ℕ → MeasurableSpace Ω)
    (hrec : ∀ s,rec s≤mΩ) {i : ℕ} (hi : i≤n) :
    Measurable[recordFiltration run.filtration rec hrec i] (scaledPath η W i) :=
  ((measurable_subtype_coe.comp (run.adapted i hi)).const_smul η⁻¹).mono le_sup_left le_rfl

omit [IsProbabilityMeasure μ] in
theorem scaledPath_memLp (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η) {i : ℕ} (hi : i≤n) :
    MemLp (scaledPath η W i) 2 P := by
  apply MemLp.const_smul (f:=fun w ↦ (W i w:Euc d)) _ η⁻¹
  have hm := measurable_subtype_coe.comp ((run.adapted i hi).mono (run.filtration.le _) le_rfl)
  apply MemLp.of_bound hm.aestronglyMeasurable (i*η+‖(x₀:Euc d)‖)
  filter_upwards [run.initial,run.steps] with w h₀ h
  have hh := h.from_start hη.le (by norm_num) (fun i _ ↦ (W i w).2) hi
  rw [h₀,mul_one] at hh
  exact (norm_le_norm_sub_add _ (x₀:Euc d)).trans (add_le_add_left hh _)

omit mΩ in
theorem scaled_motion_eq (η : ℝ) (W : ℕ → Ω → H) (i : ℕ) :
    motionStep (scaledPath η W) i=runVelocity η W i := by ext w : 1; simp [motionStep,scaledPath,runVelocity,smul_sub]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem scaled_noise_bound (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η) (i : Fin n)
    (K : Filtration ℕ mΩ) : ∀ᵐ w ∂P,‖innovation K P (scaledPath η W) i.val w‖≤2 := by
  have hv := velocity_bound run hη i
  have hb := ae_bdd_norm_condExp_of_ae_bdd_norm (m:=K i.val) hv
  filter_upwards [hv,hb] with w hvw hbw
  simp only [innovation,scaled_motion_eq,Pi.sub_apply]
  exact (norm_sub_le _ _).trans (by linarith only [hvw,hbw])

omit [IsProbabilityMeasure μ] in
/-- There is no supplied L²/adaptation hypothesis on X or centering hypothesis
on its innovations. The supplied selectors are just the opened grids. -/
theorem run_grid_cancellation (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    (J : GridRecords (recordFiltration run.filtration rec hrec) n) (τ : Ω → ℕ)
    (hτ : IsStoppingTime (recordFiltration run.filtration rec hrec) (fun w ↦ (τ w : WithTop ℕ)))
    (hstart : ∀ s w M,M∈J.grid s w → τ w≤s) (N : ℕ) (hN : N≤n) :
    let K := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let V := J.preceding (fun M w ↦ X n w-GridRecords.meanStart X n M w) N
    let A := J.preceding (fun _ w ↦ X n w-X (n-N) w) N
    let m := noiseMean K P X n N
    P[fun w ↦ ⟪J.pastVector X N w,m w⟫ | hτ.measurableSpace] =ᵐ[P] 0 ∧
    P[fun w ↦ ⟪V w,m w⟫ | hτ.measurableSpace] =ᵐ[P] P[fun w ↦ ⟪A w,m w⟫ | hτ.measurableSpace] := by
  intro K X V A m
  have hm i (hi : i≤n) : Measurable[K i] (X i) := scaledPath_adapted run rec hrec hi
  have h2 i (hi : i≤n) : MemLp (X i) 2 P := scaledPath_memLp run hη hi
  exact ⟨J.stopped_grid_cancellation X hm h2 τ hτ hstart N hN,J.terminal_signed_replacement X hm h2 τ hτ hstart N hN⟩
end LastIterate.Refinement
