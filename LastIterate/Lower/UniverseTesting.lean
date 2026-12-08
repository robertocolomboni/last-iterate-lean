module
public import LastIterate.Lower.AffineMinimax
import all LastIterate.Lower.AffineMinimax
import all LastIterate.Lower.SmallStep

/-! The affine lower experiment in arbitrary observation and seed universes.
The input is a single measurable full estimator, not a pair of estimators
selected after the law is known. The IID product and risk are those of the
lifted sample space, not code for informal universe cumulativity. -/
@[expose] public section
namespace LastIterate.UniverseTesting
open Set MeasureTheory WorstCase AffineTesting AffineMinimax
open scoped ENNReal RealInnerProductSpace
universe u v
abbrev Label := ULift.{u} Bool
noncomputable abbrev labelLaw (r : Bias) : Measure Label.{u} := (law r).map ULift.up
instance (r : Bias) : IsProbabilityMeasure (labelLaw.{u} r) :=
  (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
noncomputable abbrev liftedLoss {d : ℕ} (e : Ambient d) (G : ℝ) (w : Ambient d) (z : Label.{u}) :=
  affineLoss e G w z.down
theorem population {d : ℕ} (e : Ambient d) (G : ℝ) (r : Bias) :
    populationRisk (labelLaw.{u} r) (liftedLoss e G) = populationRisk (law r) (affineLoss e G) := by
  funext w
  apply integral_map measurable_up.aemeasurable
  exact ((measurable_of_finite (affineLoss e G w)).comp measurable_down).aestronglyMeasurable

theorem admissible {d : ℕ} {D G : ℝ} (e : Ambient d) (he : ‖e‖=1) (r : Bias)
    (hD : 0≤D) (hG : 0≤G) : PopulationLossOn (segment e D) (labelLaw.{u} r) (liftedLoss e G) G := by
  have p := affine_data e he r hD hG
  refine ⟨p.joint_measurable.comp (measurable_fst.prodMk (measurable_down.comp measurable_snd)),
    fun z ↦ p.sample_convex z.down,fun x hx y hy z ↦ p.sample_lipschitz x hx y hy z.down,?_⟩
  refine ⟨0,seg_zero e hD,?_⟩
  change Integrable (fun z : Label ↦ affineLoss e G 0 z.down) (labelLaw r)
  simp [affineLoss,SmallStep.signedLoss]

theorem lifted_minimizers {d : ℕ} {D G : ℝ} (e : Ambient d) (he : ‖e‖=1) (r : Bias)
    (hr : 0<r.val) (hD : 0≤D) (hG : 0<G) (s : Bool) :
    riskMinimizers (segment e D) (labelLaw.{u} (sideBias r s)) (liftedLoss e G) = {endCoord D s • e} ∧
    dist (0 : Ambient d) (endCoord D s • e) = D := by
  simpa only [riskMinimizers,optimalRisk,population] using endpoints_exact e he r hr hD hG s

theorem lifted_excess {d : ℕ} {D G : ℝ} (e : Ambient d) (he : ‖e‖=1) (r : Bias)
    (hr : 0≤r.val) (hD : 0≤D) (hG : 0≤G) (s : Bool) (w : Ambient d) :
    excessRisk (segment e D) (labelLaw.{u} (sideBias r s)) (liftedLoss e G) w =
      (if s then D+⟪e,w⟫ else D-⟪e,w⟫) * (r.val*G) := by
  simpa only [excessRisk,optimalRisk,population] using affine_excess e he r hr hD hG s w

variable {S : Type v} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
noncomputable abbrev expLaw (r : Bias) (n : ℕ) := ν.prod (Measure.pi (fun _ : Fin n ↦ labelLaw.{u} r))
abbrev embed {n : ℕ} (w : S × (Fin n → Bool)) : S × (Fin n → Label.{u}) :=
  (w.1,fun i ↦ ULift.up (w.2 i))
theorem iid_transport (r : Bias) (n : ℕ) :
    MeasurePreserving (embed.{u,v} (S:=S) (n:=n)) (ν.prod (sample r n)) (expLaw ν r n) :=
  (MeasurePreserving.id ν).prod (measurePreserving_pi _ _ (fun _ ↦ ⟨measurable_up,rfl⟩))

/-- For any full estimator in independently chosen universes u,v, on the
same public segment the two lifted laws retain the exact strict PAC
obstruction. No update rule or regularity on the seed is required. -/
theorem hard {d n : ℕ} {D G δ : ℝ} (e : Ambient d) (he : ‖e‖=1) (hn : 0<n)
    (hD : 0<D) (hG : 0<G) (hδ : 0<δ) (hδ' : δ≤1/8)
    (A : S × (Fin n → Label.{u}) → segment e D) (hA : Measurable A) :
    let r := chosen n δ
    let q := D*G*r.val
    ∃ s : Bool, let b := sideBias r s
                let f := fun ω ↦ excessRisk (segment e D) (labelLaw b) (liftedLoss e G) (A ω)
                Measurable f ∧ (∀ ω, f ω ∈ Icc 0 (2*q)) ∧ δ < (expLaw ν b n).real {ω | q ≤ f ω} := by
  let r := chosen n δ
  have hr : 0≤r.val := (separation_bounds ..).1
  let X (ω : S × (Fin n → Label.{u})) := ⟪e,(A ω : Ambient d)⟫
  have hX : Measurable X := (continuous_const.inner continuous_subtype_val).measurable.comp hA
  let E := {ω | 0 ≤ X ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hX
  let Z := embed.{u,v} (S:=S) (n:=n)
  have transport (b : Bias) (F : Set (S × (Fin n → Label.{u}))) (hm : MeasurableSet F) :
      (ν.prod (sample b n)).real (Z ⁻¹' F) = (expLaw ν b n).real F := by
    have hp := iid_transport.{u,v} ν b n
    rw [measureReal_def,measureReal_def,← Measure.map_apply hp.measurable hm,hp.map_eq]
  have herr := lt_of_lt_of_le (chosen_error_strict hn hδ hδ')
    (seeded_testing ν r n (Z ⁻¹' E) (hE.preimage (iid_transport ν r n).measurable))
  let event (s : Bool) := if s then E else Eᶜ
  have hevent : ∃ s : Bool, δ < (expLaw ν (sideBias r s) n).real (event s) := by
    rcases lt_max_iff.mp herr with h|h
    · exact ⟨true,h.trans_eq (transport r E hE)⟩
    · exact ⟨false,h.trans_eq (transport _ Eᶜ hE.compl)⟩
  obtain ⟨s,hs⟩ := hevent
  let f := fun ω ↦ excessRisk (segment e D) (labelLaw (sideBias r s)) (liftedLoss e G) (A ω)
  have hform (ω) : f ω = (if s then D+X ω else D-X ω)*(r.val*G) :=
    lifted_excess e he r hr hD.le hG.le s _
  refine ⟨s,?_,?_,?_⟩
  · change Measurable f
    rw [funext hform]
    cases s
    · exact (measurable_const.sub hX).mul measurable_const
    · exact (measurable_const.add hX).mul measurable_const
  · intro ω
    change f ω ∈ Icc 0 (2*(D*G*r.val))
    rw [hform]
    obtain ⟨hlo,hhi⟩ := seg_coord he (A ω).2
    have hrg := mul_nonneg hr hG.le
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte,mem_Icc] <;> constructor <;>
      nlinarith only [mul_nonneg hrg (show 0 ≤ D+X ω by dsimp [X]; linarith),
        mul_nonneg hrg (show 0 ≤ D-X ω by dsimp [X]; linarith)]
  · apply lt_of_lt_of_le hs (measureReal_mono ?_)
    intro ω hω
    change D*G*r.val ≤ f ω
    rw [hform]
    cases s
    · have hh : X ω ≤ 0 := le_of_not_ge (show ¬ 0 ≤ X ω from hω)
      simp only [Bool.false_eq_true,↓reduceIte]
      nlinarith only [mul_nonneg (mul_nonneg hr hG.le) (neg_nonneg.mpr hh)]
    · have hh : 0 ≤ X ω := hω
      simp only [↓reduceIte]
      nlinarith only [mul_nonneg (mul_nonneg hr hG.le) hh]

/-- Both statistical functionals on the same hard law. At prescribed
confidence use this as written; for the expected rate use δ=1/8. -/
theorem performance {d n : ℕ} {D G δ : ℝ} (e : Ambient d) (he : ‖e‖=1) (hn : 0<n)
    (hD : 0<D) (hG : 0<G) (hδ : 0<δ) (hδ' : δ≤1/8)
    (A : S × (Fin n → Label.{u}) → segment e D) (hA : Measurable A) :
    let r := chosen n δ
    let q := D*G*r.val
    ∃ s : Bool, let b := sideBias r s
                let f := fun ω ↦ excessRisk (segment e D) (labelLaw b) (liftedLoss e G) (A ω)
                let P := expLaw ν b n
                q*δ ≤ (∫ ω, f ω ∂P) ∧ q ≤ SmallStep.upperQuantile P f δ := by
  let r := chosen n δ
  let q := D*G*r.val
  have hq : 0≤q := mul_nonneg (mul_nonneg hD.le hG.le) (separation_bounds ..).1
  obtain ⟨s,hm,hb,hs⟩ := hard ν e he hn hD hG hδ hδ' A hA
  let P := expLaw ν (sideBias r s) n
  let f := fun ω ↦ excessRisk (segment e D) (labelLaw (sideBias r s)) (liftedLoss e G) (A ω)
  change Measurable f at hm
  change ∀ ω, f ω ∈ Icc 0 (2*q) at hb
  change δ < P.real {ω | q≤f ω} at hs
  have hi : Integrable f P := by
    apply (integrable_const (2*q)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun ω ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb ω).1] using (hb ω).2)
  refine ⟨s,(mul_le_mul_of_nonneg_left hs.le hq).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (hb ω).1) hi q),?_⟩
  apply le_csInf
  · refine ⟨2*q,by positivity,?_⟩
    have he' : {ω | f ω ≤ 2*q} = univ := eq_univ_of_forall fun ω ↦ (hb ω).2
    rw [he',probReal_univ]; linarith
  · intro z hz
    by_contra! hh
    have hsub : {ω | q ≤ f ω} ⊆ {ω | f ω ≤ z}ᶜ := fun _ h₁ h₂ ↦ (not_le.mpr hh) (h₁.trans h₂)
    have hcomp := measureReal_mono (μ:=P) hsub
    rw [probReal_compl_eq_one_sub (measurableSet_le hm measurable_const)] at hcomp
    linarith only [hcomp,hs,hz.2]
end LastIterate.UniverseTesting
