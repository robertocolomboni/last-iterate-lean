module
public import LastIterate.OraclePanel.SampleKernel
/-! Realization by the same fresh sample for all earlier points (§C, panel coupling).
No independent draw is substituted for any coordinate of a packet. -/
@[expose] public section
namespace LastIterate.OraclePanel
open MeasureTheory ProbabilityTheory Signs Set Filter Panel
open scoped RealInnerProductSpace
variable {d k : ℕ} {Z A Ω : Type*} [mZ : MeasurableSpace Z] [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
    {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ}
    {v : A → H} {w : Fin k → A → H} {h : A → Z → RowVector d}

noncomputable def samplePacket (loss : RowVector d → Z → ℝ) (v : A → H) (w : Fin k → A → H)
    (h : A → Z → RowVector d) (a : A) (z : Z) : Packet d k :=
  (h a z, fun j ↦ loss (w j a) z-loss (v a) z-⟪h a z,(w j a:RowVector d)-v a⟫)

omit [IsProbabilityMeasure μ] in
theorem samplePacket_measurable (p : PopulationLossOn H μ loss 1) (hv : Measurable v)
    (hw : ∀ j,Measurable (w j)) (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (samplePacket loss v w h)) := by
  apply hh.prodMk
  apply measurable_pi_iff.mpr
  intro j
  exact ((p.joint_measurable.comp (((hw j).comp measurable_fst).prodMk measurable_snd)).sub
    (p.joint_measurable.comp ((hv.comp measurable_fst).prodMk measurable_snd))).sub
    (hh.inner ((((measurable_subtype_coe.comp (hw j)).sub (measurable_subtype_coe.comp hv))).comp measurable_fst))

theorem samplePacket_law (p : PopulationLossOn H μ loss 1) (hv : Measurable v)
    (hw : ∀ j,Measurable (w j)) (hh : Measurable (Function.uncurry h))
    (hc : ∀ a z,‖h a z‖≤1) (hs : ∀ a z,RelativeSupport H (fun y ↦ loss y z) (v a) (h a z))
    (a : A) :
    LawSpec (imageKernel μ _ (samplePacket_measurable p hv hw hh) a)
      (∫ z,h a z ∂μ) (fun j ↦ populationRisk μ loss (w j a)-
        (populationRisk μ loss (v a)+⟪∫ z,h a z ∂μ,(w j a:RowVector d)-v a⟫)) := by
  let X := samplePacket loss v w h a
  have hm : Measurable X := (samplePacket_measurable p hv hw hh).comp measurable_prodMk_left
  have hi : Integrable (h a) μ := Integrable.of_bound (hh.comp measurable_prodMk_left).aestronglyMeasurable 1 (.of_forall (hc a))
  have hms j : Measurable (fun q : Packet d k ↦ q.2 j) := (measurable_pi_apply j).comp measurable_snd
  have hpos : MeasurableSet {q : Packet d k | ∀ j,0≤q.2 j} := by
    simp only [ofPred_forall];exact MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const (hms j)
  change LawSpec (μ.map X) _ _
  refine ⟨?_,?_,?_,integral_map hm.aemeasurable measurable_fst.aestronglyMeasurable,?_⟩
  · exact (ae_map_iff hm.aemeasurable (measurableSet_le measurable_fst.norm measurable_const)).mpr (.of_forall (hc a))
  · apply (ae_map_iff hm.aemeasurable hpos).mpr
    exact .of_forall fun z j ↦ by
      have hb := hs a z (w j a) (w j a).2
      change 0≤loss _ z-loss _ z-_
      linarith
  · intro j
    exact (integrable_map_measure (hms j).aestronglyMeasurable hm.aemeasurable).mpr
      (((p.integrable (w j a).2).sub (p.integrable (v a).2)).sub (hi.inner_const _))
  · intro j
    rw [integral_map hm.aemeasurable (hms j).aestronglyMeasurable]
    change (∫ z,loss (w j a) z-loss (v a) z-⟪h a z,(w j a:RowVector d)-v a⟫ ∂μ)=_
    have hd : Integrable (fun z ↦ loss (w j a) z-loss (v a) z) μ := (p.integrable (w j a).2).sub (p.integrable (v a).2)
    rw [integral_sub hd (hi.inner_const ((w j a:RowVector d)-v a)),
      integral_sub (p.integrable (w j a).2) (p.integrable (v a).2)]
    let b : RowVector d := (w j a:RowVector d)-v a
    have he : (∫ z,⟪h a z,b⟫ ∂μ)=⟪∫ z,h a z ∂μ,b⟫ := by
      calc _ = ∫ z,⟪b,h a z⟫ ∂μ := integral_congr_ae (.of_forall fun _ ↦ real_inner_comm ..)
           _ = _ := (integral_inner hi b).trans (real_inner_comm ..)
    rw [he];unfold populationRisk;ring

variable {η : ℝ} {n : ℕ} {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {S : ℕ → Ω → Z}
theorem samplePacket_history (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W S)
    (p : PopulationLossOn H μ loss 1) (hv : Measurable v) (hw : ∀ j,Measurable (w j))
    (hh : Measurable (Function.uncurry h)) {s : ℕ} {U : Ω → A} (hU : Measurable[run.filtration s] U)
    (i : Fin n) (hsi : s ≤ i.val) :
    let X t ω := samplePacket loss v w h (U ω) (S t ω)
    Measurable[run.filtration (i.val+1)] (X i.val) ∧
      newLaw P run.filtration X i.val =ᵐ[P] fun ω ↦ imageKernel μ _ (samplePacket_measurable p hv hw hh) (U ω) := by
  intro X
  have hu := hU.mono (run.filtration.mono hsi) le_rfl
  exact ⟨(samplePacket_measurable p hv hw hh).comp
    ((hu.mono (run.filtration.mono (Nat.le_succ _)) le_rfl).prodMk (run.sample_measurable_succ i)),
    image_conditional (run.filtration.le _) (run.observed i) (run.fresh_indep i) (run.law i)
      hu _ (samplePacket_measurable p hv hw hh)⟩

omit [MeasurableSpace A] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem samplePacket_update (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W S) (hη : 0≤η)
    (hs : ∀ a z,RelativeSupport H (fun y ↦ loss y z) (v a) (h a z)) (U : Ω → A) :
    ∀ᵐ ω ∂P,∀ i<n,∀ j,
      let a := U ω
      let X := samplePacket loss v w h a (S i ω)
      2*η*(⟪X.1,(W i ω:RowVector d)-w j a⟫-X.2 j)≤
        ‖(W i ω:RowVector d)-w j a‖^2-‖(W (i+1) ω:RowVector d)-w j a‖^2+η^2 := by
  filter_upwards [run.steps] with ω ht
  intro i hi j a X
  have hf := hs a (S i ω) (W i ω) (W i ω).2
  have hstep := ht i hi (w j a) (w j a).2
  simp only [one_pow,mul_one] at hstep
  apply le_trans _ hstep
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp [X,samplePacket]
  simp only [inner_sub_right] at hf ⊢
  linarith

end LastIterate.OraclePanel
