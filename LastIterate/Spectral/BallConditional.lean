module
public import LastIterate.Spectral.BallUnits

/-! Conditional, not just pointwise, identity on each predictable ball.
The comparison is of the actual two signed envelope values. -/
@[expose] public section
namespace LastIterate.Spectral.Ball
open Set Metric MeasureTheory ProbabilityTheory Filter Refinement

theorem cond_eq_on_event {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {A : Set Ω} (hA : MeasurableSet[m] A) {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (he : ∀ᵐ w ∂P,w∈A → f w=g w) :
    ∀ᵐ w ∂P,w∈A → P[f|m] w=P[g|m] w := by
  classical
  have hi : A.indicator f=ᵐ[P] A.indicator g := by
    filter_upwards [he] with w hw
    by_cases h : w∈A
    · simp [h,hw h]
    · simp [h]
  filter_upwards [condExp_indicator hf hA,condExp_indicator hg hA,condExp_congr_ae (m:=m) hi] with w h1 h2 h3 hw
  simpa only [indicator_of_mem hw] using h1.symm.trans (h3.trans h2)

variable {d n : ℕ} {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H K : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {x₀ : H} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}

noncomputable def gapAt {D : Set (Euc d)} {F : Euc d → ℝ} (o : ProxObjective D F)
    (η : ℝ) (W : ℕ → Ω → Euc d) (s h l : ℕ) (w : Ω) :=
  envelopeAt o (W (s+h) w) (η*l)-envelopeAt o (W s w) (η*(h+l))

theorem compact_integrable {F : Euc d → ℝ} (q : ProxObjective K F)
    (hk : IsCompact K) {Y : Ω → K} (hm : Measurable Y) {b : ℝ} (hb : 0<b) :
    Integrable (fun w ↦ envelopeAt q (Y w) b) P := by
  have h := moreau_continuous q hb
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn h.continuousOn
  simp only [envelopeAt,dite_eq_left hb]
  exact Integrable.of_bound (h.measurable.comp (measurable_subtype_coe.comp hm)).aestronglyMeasurable C
    (Eventually.of_forall fun w ↦ hC _ (Y w).2)

theorem conditional_units (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s h l : ℕ} (hl : 0<l) (hn : s+(h+l)≤n) (R : ℝ) {a : ℝ} (ha : 0<a)
    {K : Set (Euc d)} (hK : K=domain H R η (h+l)) (hk : IsCompact K)
    (q : ProxObjective K (populationRisk μ loss)) (Y : ℕ → Ω → K)
    (hm : ∀ t≤h+l,Measurable[run.filtration (s+t)] (Y t))
    (he : ∀ᵐ w ∂P,w∈event W s R → ∀ t≤h+l,(Y t w:Euc d)=W (s+t) w) :
    ∀ᵐ w ∂P,w∈event W s R →
      P[gapAt (scaleObjective q ha) (η/a) (fun t u ↦ a⁻¹ • (Y t u:Euc d)) 0 h l|run.filtration s] w =
        a⁻¹*P[gapAt o η (fun t u ↦ (W t u:Euc d)) s h l|run.filtration s] w := by
  subst K
  let f := gapAt q η (fun t u ↦ (Y t u:Euc d)) 0 h l
  let g := gapAt o η (fun t u ↦ (W t u:Euc d)) s h l
  have hl' : 0<(l:ℝ) := Nat.cast_pos.mpr hl
  have hk' : 0<(h:ℝ)+l := by positivity
  have hlu := mul_pos hη hl'
  have hku := mul_pos hη hk'
  have hm' t (ht : t≤h+l) : Measurable (Y t) := (hm t ht).mono (run.filtration.le _) le_rfl
  have hfi : Integrable f P := by
    change Integrable (fun w ↦ envelopeAt q (Y (0+h) w) (η*l)-envelopeAt q (Y 0 w) (η*((h:ℝ)+l))) P
    simpa only [Nat.zero_add,Pi.sub_def] using (compact_integrable (P:=P) q hk (hm' h (by omega)) hlu).sub
      (compact_integrable (P:=P) q hk (hm' 0 (by omega)) hku)
  have hg' t (ht : t≤n) b (hb : 0<b) : Integrable (fun u ↦ envelopeAt o (W t u) b) P := by
    simpa only [envelopeAt,dite_eq_left hb] using run_moreau_integrable run p o hη ht hb
  have hgi : Integrable g P := (hg' (s+h) (by omega) _ hlu).sub (hg' s (by omega) _ hku)
  have heq : ∀ᵐ w ∂P,w∈event W s R → f w=g w := by
    filter_upwards [he,restricted_values run p o hη hn R q] with w hw hh hA
    simp only [f,g,gapAt,Nat.zero_add,hw hA h (by omega),hw hA 0 (by omega)]
    have hb : η*(l:ℝ)≤((h+l:ℕ):ℝ)*η := by push_cast;nlinarith only [mul_nonneg (Nat.cast_nonneg h : 0≤(h:ℝ)) hη.le]
    have hc : η*((h:ℝ)+l)≤((h+l:ℕ):ℝ)*η := by push_cast;rw [mul_comm]
    simpa only [Nat.add_zero] using congrArg₂ (· - ·) (hh hA h (by omega) _ hlu hb) (hh hA 0 (by omega) _ hku hc)
  have e : gapAt (scaleObjective q ha) (η/a) (fun t u ↦ a⁻¹ • (Y t u:Euc d)) 0 h l = a⁻¹ • f := by
    funext w
    simp only [Pi.smul_apply,smul_eq_mul,gapAt,f,Nat.zero_add,mul_sub]
    rw [show η/a*(l:ℝ)=η*l/a by ring,show η/a*((h:ℝ)+l)=η*((h:ℝ)+l)/a by ring,
      restored_value q ha hlu,restored_value q ha hku]
  rw [e]
  filter_upwards [cond_eq_on_event (event_measurable run (show s≤n by omega) R) hfi hgi heq,
    condExp_smul (μ:=P) a⁻¹ f (run.filtration s)] with w hb hs hw
  rw [hs,Pi.smul_apply,smul_eq_mul,hb hw]

omit [IsProbabilityMeasure P] in
theorem exhaust_radii {Q : Ω → Prop} (W : ℕ → Ω → H) (s : ℕ)
    (hb : ∀ R : ℕ,∀ᵐ w ∂P,w∈event W s R → Q w) : ∀ᵐ w ∂P,Q w := by
  filter_upwards [ae_all_iff.mpr hb] with w hw
  obtain ⟨R,hR⟩ := exists_nat_ge ‖(W s w:Euc d)‖
  exact hw R hR

end LastIterate.Spectral.Ball
