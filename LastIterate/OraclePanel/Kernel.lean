module
public import LastIterate.OraclePanel.FrozenBlock
public import LastIterate.Panel.LocalExceptions
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Representation
/-! The actual regular conditional distribution given the *enlarged*
pre-update history, with a common random kernel fixed at the anchor
history. Product-law bounds now hold conditionally, not just for a
deterministic oracle law after suppressing the history. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped RealInnerProductSpace BigOperators unitInterval
variable {Ω A Z : Type*} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A] [mZ : MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def newLaw (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (X : ℕ → Ω → Z) (t : ℕ) (w : Ω) : Measure Z :=
  @condDistrib Ω Ω Z mZ _ _ mΩ (F t) (X t) id P _ w

theorem step_from_kernel (F : Filtration ℕ mΩ) (X : ℕ → Ω → Z) (U : Ω → A) (κ : Kernel A Z)
    (t : ℕ) (hx : Measurable (X t)) (hK : newLaw P F X t=ᵐ[P] fun w ↦ κ (U w))
    (f : Ω × Z → ℝ) (hf : Measurable[(F t).prod mZ] f) (hb : ∃ b,∀ q,‖f q‖≤b) :
    P[fun w ↦ f (w,X t w)|F t] =ᵐ[P] fun w ↦ ∫ z,f (w,z) ∂κ (U w) := by
  have hm : @Measurable Ω Ω mΩ (F t) id := Measurable.of_comap_le (by simpa using F.le t)
  have hin := hf.comp (hm.prodMk hx)
  obtain ⟨b,hb⟩ := hb
  have hi := Integrable.of_bound (μ:=P) hin.aestronglyMeasurable b (.of_forall fun w ↦ hb _)
  have h := condExp_prod_ae_eq_integral_condDistrib hm hx.aemeasurable hf.stronglyMeasurable hi
  rw [MeasurableSpace.comap_id] at h
  refine h.trans ?_
  filter_upwards [hK] with w hw
  change (∫ z,f (w,z) ∂newLaw P F X t w)=_
  rw [hw]

theorem kernel_block (F : Filtration ℕ mΩ) (X : ℕ → Ω → Z) (U : Ω → A) (κ : Kernel A Z) [IsMarkovKernel κ]
    (s N : ℕ) (hU : Measurable[F s] U) (hX : ∀ i<N,Measurable[F (s+i+1)] (X (s+i)))
    (hK : ∀ i<N,newLaw P F X (s+i)=ᵐ[P] fun w ↦ κ (U w))
    (j : ℕ) (hj : j≤N) (f : Ω × (Fin j → Z) → ℝ) (hf : Measurable[(F s).prod inferInstance] f)
    {b : ℝ} (hb : ∀ z,‖f z‖≤b) :
    P[fun w ↦ f (w,fun i ↦ X (s+i.val) w)|F s] =ᵐ[P]
      fun w ↦ ∫ z,f (w,z) ∂Measure.pi (fun _ : Fin j ↦ κ (U w)) := by
  obtain ⟨D,hm,hmap⟩ := κ.exists_measurable_map_eq_unitInterval
  let ρ : Measure I := volume
  have hD a : MeasurePreserving (D a) ρ (κ a) := ⟨hm.comp measurable_prodMk_left,hmap a⟩
  have hstep : Frozen F X U D ρ P s N := by
    intro i hi q hq hqb
    have hx := (hX i hi).mono (F.le _) le_rfl
    refine (step_from_kernel F X U κ (s+i) hx (hK i hi) q hq hqb).trans ?_
    apply Eventually.of_forall; intro w
    exact ((hD (U w)).hasLaw.integral_comp (hq.comp measurable_prodMk_left).aestronglyMeasurable).symm
  refine (frozen_block F X U D s N hU hm hX hstep j hj f hf hb).trans ?_
  apply Eventually.of_forall;intro w
  have hp := measurePreserving_pi (fun _ : Fin j ↦ ρ) (fun _ : Fin j ↦ κ (U w)) (fun _ ↦ hD (U w))
  exact hp.hasLaw.integral_comp (hf.comp measurable_prodMk_left).aestronglyMeasurable

variable {d k r : ℕ}
theorem conditional_sign (F : Filtration ℕ mΩ) (X : ℕ → Ω → Packet d k) (U : Ω → A)
    (κ : Kernel A (Packet d k)) [IsMarkovKernel κ] {s N : ℕ} (hU : Measurable[F s] U)
    (hX : ∀ i<N,Measurable[F (s+i+1)] (X (s+i)))
    (hK : ∀ i<N,newLaw P F X (s+i)=ᵐ[P] fun w ↦ κ (U w))
    (a : Ω → Setup d k r) (ha : Measurable[F s] a)
    (hLaw : ∀ᵐ w ∂P,LawSpec (κ (U w)) (a w).1.1 (a w).1.2)
    {c C γ : ℝ} {Q : ℕ} (hs : OneSidedSignConclusions.{0} c C γ Q)
    (hdate : ∀ᵐ w ∂P,∃ t,1≤t ∧ GeometricSchedule Q t (a w).2 ∧ ∀ i,(a w).2 i≤N)
    (hr : C*((d+k:ℕ)+1:ℝ)≤r) :
    let E := {w | (a w,fun i : Fin N ↦ X (s+i.val) w)∈failure d k r N (γ*r)}
    MeasurableSet[F (s+N)] E ∧ CondSmall P (F s) E (exp (-c*r)) := by
  classical
  intro E
  let B := failure d k r N (γ*r)
  let f (q : Ω × (Fin N → Packet d k)) := B.indicator (fun _ ↦ (1:ℝ)) (a q.1,q.2)
  have hB := measurable_failure d k r N (γ*r)
  have hf : Measurable[(F s).prod inferInstance] f :=
    (measurable_const.indicator hB).comp ((ha.comp measurable_fst).prodMk measurable_snd)
  have hb (q) : ‖f q‖≤1 := by dsimp [f];rw [Set.indicator_apply];split <;> norm_num
  have h := kernel_block F X U κ s N hU hX hK N le_rfl f hf hb
  have he : (fun w ↦ f (w,fun i : Fin N ↦ X (s+i.val) w))=E.indicator (fun _ ↦ (1:ℝ)) := by
    funext w;by_cases hx : (a w,fun i : Fin N ↦ X (s+i.val) w)∈B <;> simp [f,E,B,hx] at *
  have hvec : Measurable[F (s+N)] (fun w (i:Fin N) ↦ X (s+i.val) w) := by
    let := F (s+N)
    exact measurable_pi_iff.mpr fun i ↦ (hX i.val i.isLt).mono (F.mono (by omega)) le_rfl
  refine ⟨((ha.mono (F.mono (Nat.le_add_right s N)) le_rfl).prodMk hvec) hB,?_⟩
  rw [he] at h
  filter_upwards [h,hLaw,hdate] with w hw hl hd
  obtain ⟨t,ht,hdate',hn⟩ := hd
  have hsec : (fun z ↦ f (w,z))=(Prod.mk (a w) ⁻¹' B).indicator (fun _ ↦ (1:ℝ)) := by
    funext y;by_cases he : (a w,y)∈B <;> simp [f,he]
  rw [hw,hsec,integral_indicator_const _ (measurable_prodMk_left hB)]
  simpa only [smul_eq_mul,mul_one] using failure_section (a w) hl hs ht hdate' hn hr
end LastIterate.OraclePanel
