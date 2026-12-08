module

public import LastIterate.Panel.LocalScoresSupport

/-! # Conditional suffix signs after random comparison points are fixed -/
public section
namespace LastIterate.Panel

open Filter MeasureTheory ProbabilityTheory Set LastIterate.Signs
open scoped RealInnerProductSpace BigOperators Topology

universe u
variable {q r N : ℕ} {Z : Type u} {A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
variable {μ : Measure Z} [IsProbabilityMeasure μ]

/-- Real-valued success count with a real cap. -/
@[expose] noncomputable def weakPassCount (x : Fin r → RowVector q) (v : RowVector q) (b : ℝ) : ℝ :=
  ∑ i, if -b ≤ ⟪v,x i⟫ then 1 else 0

theorem weakPassCount_eq_card (x : Fin r → RowVector q) (v : RowVector q) (b : ℝ) :
    weakPassCount x v b = ((Finset.univ.filter fun i ↦ -b ≤ ⟪v,x i⟫).card:ℝ) := by
  simp [weakPassCount,Finset.sum_boole]

theorem weakPassCount_ge_signDateCount (x : Fin r → RowVector q) (v : RowVector q)
    {b : EReal} {a : ℝ} (h : b ≤ a) : (signDateCount x v b : ℝ) ≤ weakPassCount x v a := by
  classical
  rw [weakPassCount_eq_card,signDateCount]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, EReal.coe_le_coe_iff.mp
    ((EReal.neg_le_neg_iff.mpr h).trans (Finset.mem_filter.mp hi).2)⟩

theorem isOpen_weakPassCount_lt {Y : Z → RowVector q} {B : ℝ} (hB : ∀ z, ‖Y z‖ ≤ B)
    (x : Fin r → RowVector q) (s : ℝ) : IsOpen {v | weakPassCount x v (scoreCap μ Y v) < s} := by
  classical
  let D (i : Fin r) := {v : RowVector q | -scoreCap μ Y v ≤ ⟪v,x i⟫}
  have hD i : IsClosed (D i) := isClosed_le (continuous_scoreCap hB).neg (by fun_prop)
  let I (i : Fin r) (v : RowVector q) : ℝ := if v ∈ D i then 1 else 0
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have ht i : ∀ᶠ w in 𝓝 v, I i w ≤ I i v := by
    by_cases h : v ∈ D i
    · filter_upwards with w; simp [I,h]; split <;> norm_num
    · filter_upwards [(hD i).isOpen_compl.mem_nhds h] with w hw
      simp [I,h,show w ∉ D i from hw]
  filter_upwards [eventually_all.mpr ht] with w hw
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hw i)).trans_lt hv

/-- Canonical joint failure set, with no sample-dependent choice of a null
exception. The first argument can encode both past-dependent earlier
comparison points and independent auxiliary lags. -/
@[expose] noncomputable def panelSignFailure (μ : Measure Z) (Y : A → Z → RowVector q)
    (k : A → Fin r → ℕ) (n : ℕ) (s : ℝ) : Set (A × (Fin n → Z)) :=
  {p | ∃ v, weakPassCount (fun i ↦ suffixValue (fun j z ↦ Y p.1 (z j)) (k p.1 i) p.2)
    v (scoreCap μ (Y p.1) v) < s}

theorem measurableSet_panelSignFailure {Y : A → Z → RowVector q}
    (hY : Measurable (Function.uncurry Y)) (hB : ∀ a, ∃ B : ℝ, ∀ z, ‖Y a z‖ ≤ B)
    {k : A → Fin r → ℕ} (hk : Measurable k) (n : ℕ) (s : ℝ) :
    MeasurableSet (panelSignFailure μ Y k n s) := by
  classical
  let S (p : A × (Fin n → Z)) (i : Fin r) := suffixValue (fun j z ↦ Y p.1 (z j)) (k p.1 i) p.2
  have hS i : Measurable (fun p ↦ S p i) := by
    simp only [S,suffixValue,Finset.sum_filter]
    apply Finset.measurable_fun_sum
    intro j _
    have hdate : Measurable (fun p : A × (Fin n → Z) ↦ k p.1 i) := ((measurable_pi_apply i).comp hk).comp measurable_fst
    have hf : Measurable (fun p : A × (Fin n → Z) ↦ Y p.1 (p.2 j)) := hY.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    apply hf.ite _ measurable_const
    exact measurableSet_le (measurable_const.sub hdate) measurable_const
  let D := TopologicalSpace.denseSeq (RowVector q)
  let E (j : ℕ) := {p : A × (Fin n → Z) | weakPassCount (S p) (D j) (scoreCap μ (Y p.1) (D j)) < s}
  have hE j : MeasurableSet (E j) := by
    apply measurableSet_lt _ measurable_const
    apply Finset.measurable_fun_sum
    intro i _
    apply measurable_const.ite _ measurable_const
    exact measurableSet_le ((measurable_scoreCap hY hB _).comp measurable_fst).neg
      ((innerSL ℝ (D j)).continuous.measurable.comp (hS i))
  have he : panelSignFailure μ Y k n s = ⋃ j, E j := by
    ext p
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨B,hb⟩ := hB p.1
      obtain ⟨j,hw⟩ := (TopologicalSpace.denseRange_denseSeq (RowVector q)).exists_mem_open
        (isOpen_weakPassCount_lt (μ := μ) hb (S p) s) ⟨v,hv⟩
      exact mem_iUnion.mpr ⟨j,hw⟩
    · intro hp; obtain ⟨j,hj⟩ := mem_iUnion.mp hp; exact ⟨D j,hj⟩
  rw [he]; exact MeasurableSet.iUnion hE

/-- For each fixed value of the past parameter, the section of the
*same* joint bad event is bounded by the original suffix sign theorem. -/
theorem panelSignFailure_section {c C γ : ℝ} {Q : ℕ} (hs : OneSidedSignConclusions.{u} c C γ Q)
    {Y : A → Z → RowVector q} (hY : Measurable (Function.uncurry Y))
    {k : A → Fin r → ℕ} (a : A) {B t : ℝ} (hB : ∀ z, ‖Y a z‖ ≤ B)
    (h0 : (∫ z, Y a z ∂μ) = 0) (ht : 1 ≤ t) (hk : GeometricSchedule Q t (k a))
    (hn : ∀ i, k a i ≤ N) (hr : C*((q:ℝ)+1) ≤ r) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real (Prod.mk a ⁻¹' panelSignFailure μ Y k N (γ*r)) ≤ Real.exp (-c*r) := by
  let ν := μ.map (Y a)
  let P := Measure.pi (fun _ : Fin N ↦ μ)
  let X (j : Fin N) (z : Fin N → Z) := Y a (z j)
  have hm : Measurable (Y a) := hY.comp measurable_prodMk_left
  have hν : MeasurePreserving (Y a) μ ν := ⟨hm,rfl⟩
  let : IsProbabilityMeasure ν := hν.hasLaw.isProbabilityMeasure_iff.mp inferInstance
  have hX j : HasLaw (X j) ν P := hν.comp_hasLaw (measurePreserving_eval (fun _ : Fin N ↦ μ) j).hasLaw
  have hi : iIndepFun X P := iIndepFun_pi (fun _ ↦ hm.aemeasurable)
  have hin : Integrable id ν := hν.integrable_comp aestronglyMeasurable_id |>.mp
    (Integrable.of_bound hm.aestronglyMeasurable B (.of_forall hB))
  have hz : (∫ z, z ∂ν)=0 := hν.hasLaw.integral_eq.symm.trans h0
  obtain ⟨D,_,hD,hgood⟩ := hs.reversedSuffixes hi hX hin hz ht (k a) hk hn hr
  refine (measureReal_mono (μ := P) (s₂ := D) ?_).trans hD
  intro z hbad
  by_contra hdz
  obtain ⟨v,hv⟩ := hbad
  have hcap := projectionEssSup_le_scoreCap (μ := μ) hm hB v
  have hbound := (hgood z hdz v (hcap.trans_lt (EReal.coe_lt_top _))).trans (weakPassCount_ge_signDateCount _ v hcap)
  exact (not_lt_of_ge hbound) hv

/-- On an arbitrary history sigma-field, the fresh independent vector of
observations has product law. Pull back the joint event after fixing the
history-measurable parameters, obtaining the true conditional estimate. -/
theorem condExp_panelSignFailure {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {c C γ : ℝ} {Q : ℕ}
    (hs : OneSidedSignConclusions.{u} c C γ Q) {Y : A → Z → RowVector q}
    (hY : Measurable (Function.uncurry Y)) (hB : ∀ a, ∃ B : ℝ, ∀ z, ‖Y a z‖ ≤ B)
    (h0 : ∀ a, (∫ z, Y a z ∂μ) = 0) {k : A → Fin r → ℕ} (hk : Measurable k)
    {U : Ω → A} (hU : Measurable[m] U) {S : Ω → Fin N → Z} (hS : Measurable S)
    (hind : Indep m (MeasurableSpace.comap S inferInstance) P)
    (hL : P.map S = Measure.pi (fun _ ↦ μ))
    (hdate : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ GeometricSchedule Q t (k (U ω)) ∧ ∀ i, k (U ω) i ≤ N)
    (hr : C*((q:ℝ)+1) ≤ r) :
    P[({ω | (U ω,S ω) ∈ panelSignFailure μ Y k N (γ*r)}).indicator (fun _ ↦ (1:ℝ)) | m]
      ≤ᵐ[P] fun _ ↦ Real.exp (-c*r) := by
  classical
  let D := panelSignFailure μ Y k N (γ*r)
  have hD : MeasurableSet D := measurableSet_panelSignFailure hY hB hk N _
  let F (p : Ω × (Fin N → Z)) := D.indicator (fun _ ↦ (1:ℝ)) (U p.1,p.2)
  have hF : Measurable[m.prod inferInstance] F := (measurable_const.indicator hD).comp
    ((hU.comp measurable_fst).prodMk measurable_snd)
  let B := {ω | (U ω,S ω) ∈ D}
  have hmB : MeasurableSet B := ((hU.mono hm le_rfl).prodMk hS) hD
  have he : (fun ω ↦ F (ω,S ω)) = B.indicator (fun _ ↦ 1) := by
    funext ω; by_cases h : (U ω,S ω)∈D <;> simp [B,F,h]
  have h := condExp_fresh_sample hm hS hind hL hF (he ▸ (integrable_const _).indicator hmB)
  rw [he] at h
  apply h.le.trans
  filter_upwards [hdate] with ω hdate'
  change (∫ z, F (ω,z) ∂Measure.pi (fun _ ↦ μ)) ≤ _
  have hsec : (fun z ↦ F (ω,z)) = (Prod.mk (U ω) ⁻¹' D).indicator (fun _ ↦ 1) := by
    funext z; by_cases hh : (U ω,z)∈D <;> simp [F,hh]
  obtain ⟨t,ht,hk',hn⟩ := hdate'
  obtain ⟨b,hb⟩ := hB (U ω)
  rw [hsec,integral_indicator_const _ (measurable_prodMk_left hD)]
  simpa using panelSignFailure_section hs hY (U ω) hb (h0 _) ht hk' hn hr

end LastIterate.Panel
