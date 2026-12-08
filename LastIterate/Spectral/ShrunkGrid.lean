module
public import LastIterate.Spectral.CenterBridge
public import LastIterate.Spectral.OneWindow
public import LastIterate.Spectral.Prefix
/-! Actual conditional pre-energy on a retained window selected from
the old residual. The true terminal date s+h may precede the horizon n. -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement Refined
open scoped BigOperators Classical
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def radiusK : ℝ := (30400*sqrt 2)^2
@[expose] noncomputable def radiusL : ℝ := (30400*sqrt 4)^4
@[expose] noncomputable def oneCost : ℝ := 24000*energyFactor 1 radiusK radiusL
omit mΩ [IsProbabilityMeasure μ] in
theorem normal_value (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (W : ℕ → Ω → H)
    (t : ℕ) {v : ℕ} (hv : 0<v) (w : Ω) :
    envelopeAt (scaleObjective o hη) (scaledPath η W t w) v=η⁻¹*value o η W t v w := by
  have hv' : 0<(v:ℝ) := Nat.cast_pos.mpr hv
  unfold scaledPath value
  rw [rescale_envelope o hη hv',mul_comm η (v:ℝ),envelopeAt,dite_eq_left (mul_pos hv' hη)]

theorem value_integrable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {t v : ℕ} (ht : t≤n) (hv : 0<v) :
    Integrable (value o η W t v) P := by
  have ha := mul_pos hη (Nat.cast_pos.mpr hv : 0<(v:ℝ))
  change Integrable (fun w ↦ envelopeAt o (W t w) (η*v)) P
  simpa only [envelopeAt,dite_eq_left ha] using run_moreau_integrable run p o hη ht ha

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
private theorem rescale_cond_diff (U : MeasurableSpace Ω) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (W : ℕ → Ω → H) {a b v j : ℕ} (hv : 0<v) (hj : 0<j)
    (ha : Integrable (value o η W a v) P) (hb : Integrable (value o η W b j) P) :
    let := mΩ
    P[fun w ↦ envelopeAt (scaleObjective o hη) (scaledPath η W a w) v -
      envelopeAt (scaleObjective o hη) (scaledPath η W b w) j | U] =ᵐ[P]
    fun w ↦ η⁻¹*(P[value o η W a v|U] w-P[value o η W b j|U] w) := by
  let := mΩ
  have e : (fun w ↦ envelopeAt (scaleObjective o hη) (scaledPath η W a w) v-
      envelopeAt (scaleObjective o hη) (scaledPath η W b w) j) = η⁻¹ • (value o η W a v-value o η W b j) := by
    funext w
    simp only [normal_value o hη W a hv,normal_value o hη W b hj,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub]
  rw [e]
  filter_upwards [condExp_smul (μ:=P) η⁻¹ (value o η W a v-value o η W b j) U,condExp_sub ha hb U] with w he hw
  rw [he,Pi.smul_apply,smul_eq_mul,hw,Pi.sub_apply]

theorem shrunk_grid (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hd : 0<d) {s h k m l : ℕ}
    (hh : 0<h) (hhk : h≤k) (hkh : k≤2*h) (hn : s+h≤n) (hm : m≤h) (hl : 0<l) (hlm : l≤m)
    {T : ℝ} (hT : log ((m:ℝ)/l)≤T) (hw : 2≤T/d) :
    ∀ᵐ w ∂P,shrink h (severity o η W s k w)=m →
      P[value o η W (s+h) l | run.filtration s] w-P[value o η W (s+h) m | run.filtration s] w ≤
        η*oneCost*(1+profile d T) := by
  let E := {w | shrink h (severity o η W s k w)=m}
  let r := prefix_run run hn
  have he : r.filtration s=run.filtration s := prefix_field run hn (by omega)
  have hE : MeasurableSet[r.filtration s] E :=
    (shrink_measurable r o hη (by omega) (by omega) h) (measurableSet_singleton m)
  have hh' := one_window_grid r p hη o hd hl hlm (show s+m≤s+h by omega) E hE hT hw
    (show 0≤radiusK from sq_nonneg _) (show 0≤radiusL by unfold radiusL;positivity)
    (fun j hj hjm ↦ shrunk_inputs r p o hη hh hhk hkh le_rfl hm hj hjm)
  rw [he] at hh'
  have hdif := rescale_cond_diff (P:=P) (run.filtration s) o hη W hl (hl.trans_le hlm)
    (value_integrable run p o hη hn hl) (value_integrable run p o hη hn (hl.trans_le hlm))
  filter_upwards [hh',hdif] with w hit eq
  intro hc
  have hz := hit hc
  rw [eq] at hz
  exact (le_of_eq (show _=η*(η⁻¹*(P[value o η W (s+h) l|run.filtration s] w-
      P[value o η W (s+h) m|run.filtration s] w)) by rw [←mul_assoc,mul_inv_cancel₀ hη.ne',one_mul])).trans
    ((mul_le_mul_of_nonneg_left hz hη.le).trans_eq (mul_assoc _ _ _).symm)

theorem shrunk_bridge (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s h k m l : ℕ}
    (hh : 0<h) (hhk : h≤k) (hkh : k≤2*h) (hn : s+h≤n) (hm : m≤h) (hm' : 0<m) (hlm : l≤m) :
    ∀ᵐ w ∂P,shrink h (severity o η W s k w)=m →
      P[value o η W (s+h) m | run.filtration s] w-P[value o η W (s+h-m) (l+m) | run.filtration s] w ≤
        η*(5*radiusK) := by
  let X := scaledPath η W
  let o' := scaleObjective o hη
  let R := rowRadius o' X (s+h) m
  let A w := envelopeAt o' (X (s+h) w) m-envelopeAt o' (X (s+h-m) w) (l+m:ℕ)
  let F := run.filtration s
  let := mΩ
  have iv (t v : ℕ) (ht : t≤n) (hv : 0<v) : Integrable (fun w ↦ envelopeAt o' (X t w) v) P := by
    simp_rw [show ∀ w,envelopeAt o' (X t w) v=η⁻¹*value o η W t v w from normal_value o hη W t hv]
    exact (value_integrable run p o hη ht hv).const_mul _
  have hmR i (hi : i≤s+h) : Measurable (X i) :=
    (measurable_subtype_coe.comp ((run.adapted i (hi.trans hn)).mono (run.filtration.le i) le_rfl)).const_smul η⁻¹
  have hR := rowRadius_memLp o' X hmR (fun _ hi ↦ scaledPath_memLp run hη (hi.trans hn)) hm' (by omega)
  have iR : Integrable (fun w ↦ R w^2) P := (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mp hR
  have iA : Integrable A P := (iv _ _ hn hm').sub (iv _ _ (by omega) (by omega))
  have hmpos : 0<(m:ℝ) := Nat.cast_pos.mpr hm'
  have hmon := condExp_mono (m:=F) iA (iR.smul (5/(m:ℝ))) (Eventually.of_forall
    (fun w ↦ center_bridge o' X w hm' hlm (by omega : m≤s+h)))
  have hdif := rescale_cond_diff (P:=P) F o hη W hm' (show 0<l+m by omega)
    (value_integrable run p o hη hn hm') (value_integrable run p o hη (show s+h-m≤n by omega) (by omega))
  have hr := shrunk_inputs run p o hη hh hhk hkh hn hm hm' (le_refl m)
  filter_upwards [hmon,hdif,hr,condExp_smul (μ:=P) (5/(m:ℝ)) (fun w ↦ R w^2) F] with w hb he hr hmul
  intro hc
  change P[A|F] w≤_ at hb
  change P[A|F] w=_ at he
  rw [he,hmul,Pi.smul_apply,smul_eq_mul] at hb
  have hupper : η⁻¹*(P[value o η W (s+h) m|F] w-P[value o η W (s+h-m) (l+m)|F] w)≤5*radiusK := by
    refine hb.trans ((mul_le_mul_of_nonneg_left (hr hc).1 (by positivity : 0≤5/(m:ℝ))).trans_eq ?_)
    change (5/(m:ℝ))*(radiusK*m)=5*radiusK
    field_simp
  exact (le_of_eq (show _=η*(η⁻¹*(P[value o η W (s+h) m|F] w-P[value o η W (s+h-m) (l+m)|F] w))
    by rw [←mul_assoc,mul_inv_cancel₀ hη.ne',one_mul])).trans (mul_le_mul_of_nonneg_left hupper hη.le)
end LastIterate.Spectral
