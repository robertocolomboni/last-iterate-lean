module
public import LastIterate.Refinement.SignedDrift
public import LastIterate.Spectral.OneRecord
/-! Sum the genuine signed decrement from any fixed start while retaining
every conditional residual. The history on each intermediate step is
reduced to the original starting history by the tower law. -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement
open scoped BigOperators Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
theorem cond_increments (G : Filtration ℕ mΩ) (s h : ℕ) (Y B : ℕ → Ω → ℝ)
    (hY : ∀ i≤h,Integrable (Y i) P) (hB : ∀ i<h,Integrable (B i) P)
    (hstep : ∀ i<h,P[Y (i+1) | G (s+i)] ≤ᵐ[P] Y i+B i) :
    ∀ᵐ w ∂P,P[Y h | G s] w≤P[Y 0 | G s] w+∑ i∈range h,P[B i | G s] w := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hi := ih (fun i hi ↦ hY i (by omega)) (fun i hi ↦ hB i (by omega)) (fun i hi ↦ hstep i (by omega))
    have hlast := condExp_mono (m:=G s) integrable_condExp ((hY h (by omega)).add (hB h (by omega))) (hstep h (by omega))
    have ht := condExp_condExp_of_le (μ:=P) (f:=Y (h+1)) (G.mono (Nat.le_add_right ..)) (G.le (s+h))
    filter_upwards [hi,hlast,ht,condExp_add (hY h (by omega)) (hB h (by omega)) (G s)] with w rec hh eq e
    rw [eq,e,Pi.add_apply] at hh
    rw [sum_range_succ]; linarith only [rec,hh]

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)}
    {loss : Euc d → Z → ℝ} {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
@[expose] noncomputable def value (o : ProxObjective H (populationRisk μ loss)) (η : ℝ)
    (W : ℕ → Ω → H) (t v : ℕ) (w : Ω) : ℝ := envelopeAt o (W t w) (η*v)
@[expose] noncomputable def severity (o : ProxObjective H (populationRisk μ loss)) (η : ℝ)
    (W : ℕ → Ω → H) (t v : ℕ) (w : Ω) : ℝ := (o.proxDisplacement (η*v) (W t w))^2/(η^2*v)

theorem severity_integrable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {t v : ℕ} (ht : t≤n) (hv : 0<v) :
    Integrable (severity o η W t v) P := by
  have hv' : 0<(v:ℝ) := Nat.cast_pos.mpr hv
  have ha := mul_pos hη hv'
  have hm := (o.proxDisplacement_lipschitz ha).continuous.measurable.comp <|
    measurable_subtype_coe.comp ((run.adapted t ht).mono (run.filtration.le t) le_rfl)
  have hL x (hx : x∈H) y (hy : y∈H) : |populationRisk μ loss x-populationRisk μ loss y|≤‖x-y‖ := by simpa using p.abs_risk_sub_le hx hy
  apply (integrable_const ((η*v)^2/(η^2*v))).mono' ((hm.pow_const (2:ℕ)).div_const _).aestronglyMeasurable
  apply Eventually.of_forall; intro w
  have h₀ : 0≤o.proxDisplacement (η*v) (W t w) := by rw [o.proxDisplacement_eq ha]; positivity
  change ‖(o.proxDisplacement (η*v) (W t w))^2/(η^2*v)‖≤_
  rw [Real.norm_of_nonneg (by positivity : 0≤(o.proxDisplacement (η*v) (W t w))^2/(η^2*v))]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ (prox_cap o hL ha (W t w).2) 2) (by positivity)

theorem signed_segment (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s h k : ℕ} (hk : h<k) (hs : s+h≤n) :
    ∀ᵐ w ∂P,P[value o η W (s+h) (k-h) | run.filtration s] w-value o η W s k w ≤
      ∑ i∈range h,(η/(2*((k-i:ℕ)-1:ℝ)))*(1-P[severity o η W (s+i) (k-i) | run.filtration s] w) := by
  let F := run.filtration
  let Y i := value o η W (s+i) (k-i)
  let A i := severity o η W (s+i) (k-i)
  let O : Ω → ℝ := fun _ ↦ 1
  let c i := η/(2*((k-i:ℕ)-1:ℝ))
  let B i := c i • (O-A i)
  have hO : Integrable O P := integrable_const 1
  have hY i (hh : i≤h) : Integrable (Y i) P := by
    have h₀ : 0<(k-i:ℕ) := by omega
    have ha : 0<η*((k-i:ℕ):ℝ) := by positivity
    change Integrable (fun w ↦ envelopeAt o (W (s+i) w) (η*((k-i:ℕ):ℝ))) P
    simpa only [envelopeAt,dite_eq_left ha] using run_moreau_integrable run p o hη (k:=s+i) (by omega) ha
  have hA i (hh : i<h) : Integrable (A i) P := severity_integrable run p o hη (by omega) (by omega)
  have hB i (hh : i<h) : Integrable (B i) P := (hO.sub (hA i hh)).smul (c i)
  have hloc i (hh : i<h) : P[Y (i+1) | F (s+i)]≤ᵐ[P] Y i+B i := by
    have hv : 1<((k-i:ℕ):ℝ) := by exact_mod_cast (show 1<k-i by omega)
    have hv' : ((k-(i+1):ℕ):ℝ)=((k-i:ℕ):ℝ)-1 := by rw [show (k-i)=(k-(i+1))+1 by omega]; push_cast;ring
    have a : 0<η*((k-i:ℕ):ℝ) := mul_pos hη (by linarith)
    have b : 0<η*(((k-i:ℕ):ℝ)-1) := mul_pos hη (by linarith)
    have he : Y (i+1)=fun w ↦ moreau o (η*(((k-i:ℕ):ℝ)-1)) b (W ((s+i)+1) w) := by
      ext w; simp only [Y,value,envelopeAt,hv',dite_eq_left b,Nat.add_assoc]
    filter_upwards [conditional_signed_drift run p o hη ⟨s+i,by omega⟩ hv] with w hw
    rw [he]
    change _≤envelopeAt o (W (s+i) w) (η*((k-i:ℕ):ℝ))+c i*(1-A i w)
    simp only [envelopeAt,dite_eq_left a]
    change _-moreau o _ a _≤η*(1-A i w)/(2*(((k-i:ℕ):ℝ)-1)) at hw
    apply sub_le_iff_le_add'.mp
    exact hw.trans_eq (by dsimp only [c]; ring)
  have hz := cond_increments F s h Y B hY hB hloc
  have hmY : Measurable[F s] (Y 0) := by
    have hpos : 0<η*(k:ℝ) := by positivity [show 0<k by omega]
    have hx : Measurable[F s] (W s) := run.adapted s (by omega)
    change Measurable[F s] (fun w ↦ envelopeAt o (W (s+0) w) (η*((k-0:ℕ):ℝ)))
    simpa only [envelopeAt,Nat.sub_zero,Nat.add_zero,dite_eq_left hpos,Function.comp_def] using
      (feasible_moreau_measurable p o hpos).comp hx
  have hcond i (hh : i∈range h) : P[B i | F s] =ᵐ[P] c i • (O-P[A i | F s]) := by
    filter_upwards [condExp_smul (μ:=P) (c i) (O-A i) (F s),condExp_sub hO (hA i (mem_range.mp hh)) (F s)] with w e₁ e₂
    rw [show P[B i | F s] w=_ from e₁,Pi.smul_apply,e₂,Pi.sub_apply,show P[O | F s]=O from condExp_const (F.le _) 1];rfl
  rw [condExp_of_stronglyMeasurable (F.le _) hmY.stronglyMeasurable (hY 0 (Nat.zero_le _))] at hz
  filter_upwards [hz,ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hcond i))] with w hr hw
  have hh : (∑ i∈range h,P[B i | F s] w)=∑ i∈range h,c i*(1-P[A i | F s] w) := sum_congr rfl (fun i hi ↦ hw i hi)
  rw [hh] at hr
  exact sub_le_iff_le_add'.mpr (by simpa only [Y,Nat.add_zero,Nat.sub_zero] using hr)
end LastIterate.Spectral
