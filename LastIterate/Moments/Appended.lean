module
public import LastIterate.Moments.RiskSteps
import all LastIterate.PopulationRisk

/-! The extra independent sample is the second coordinate of P.prod μ.
The original finite record is pulled back unchanged through the first. -/
public section
namespace LastIterate.Moments.Trajectory
open MeasureTheory Set Filter
variable {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z}
    [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {L : Z → ℝ}
    {η M : ℝ} {n : ℕ} {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : Fin n → Ω → Z}
variable (r : Trajectory P μ H loss L η n x₀ seed W z) (l : SampleObjective H μ loss L)

@[expose] noncomputable def extended (_ : Trajectory P μ H loss L η n x₀ seed W z)
    (l : SampleObjective H μ loss L) (hη : 0<η) (t : ℕ) (q : Ω × Z) : H :=
  if t≤n then W t q.1 else l.update hη (W n q.1) q.2

omit [BorelSpace E] [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem extended_original (hη : 0<η) {t : ℕ} (ht : t≤n) (q : Ω × Z) :
    r.extended l hη t q=W t q.1 := ite_eq_left ht

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem extended_measurable (hη : 0<η) (t : ℕ) : Measurable (r.extended l hη t) := by
  unfold extended
  by_cases ht : t≤n
  · simp only [ite_eq_left ht]
    exact (r.meas ht).comp measurable_fst
  · simp only [ite_eq_right ht]
    exact (l.update_measurable hη).comp
      (((r.meas (t := n) le_rfl).comp measurable_fst).prodMk measurable_snd)

omit [BorelSpace E] [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem extended_step (hη : 0<η) (q : Ω × Z) :
    ProximalModelStep H η (L q.2) (r.extended l hη n q) (r.extended l hη (n+1) q)
      (fun v ↦ loss v q.2) (fun v ↦ loss v q.2) := by
  simpa only [extended,ite_true,le_refl,ite_eq_right (Nat.not_succ_le_self n)] using l.update_model hη (W n q.1) q.2

include r l in
theorem extended_L2 (hη : 0<η) :
    MemLp (fun q ↦ (r.extended l hη (n+1) q:E)) 2 (P.prod μ) := by
  have hx := (r.state_L2 l hη n le_rfl).comp_fst μ
  have hL := (l.second.comp_snd P).const_mul η
  apply (hx.norm.add hL).mono' (measurable_subtype_coe.comp (r.extended_measurable l hη _)).aestronglyMeasurable
  apply Eventually.of_forall
  intro q
  have h := one_step hη (r.extended_step l hη q) (r.extended l hη n q).2
  simp only [sub_self,norm_zero,zero_pow (by decide : 2≠0),mul_zero,zero_sub,extended_original r l hη le_rfl] at h
  apply (norm_le_norm_add_norm_sub' _ (W n q.1:E)).trans (add_le_add le_rfl ?_)
  change ‖(r.extended l hη (n+1) q:E)-W n q.1‖ ≤ η*L q.2
  nlinarith only [h,mul_nonneg hη.le (l.nonneg q.2)]

/-- Final independent increment, with the actual appended output in the
negative terminal energy. Fubini removes the independent coordinate only
after applying the model inequality to this update. -/
theorem appended_comparison (hη : 0<η) (hM : (∫ z,L z^2 ∂μ)≤M^2)
    {u : Ω → H} (hu : Measurable u) (hu2 : MemLp (fun ω ↦ (u ω:E)) 2 P) :
    2*η*((∫ ω,populationRisk μ loss (W n ω) ∂P)-(∫ ω,populationRisk μ loss (u ω) ∂P)) ≤
      energy P (W n) u - energy (P.prod μ) (r.extended l hη (n+1)) (u ∘ Prod.fst) + η^2*M^2 := by
  let X : Ω × Z → H := (W n) ∘ Prod.fst
  let U : Ω × Z → H := u ∘ Prod.fst
  let Y := r.extended l hη (n+1)
  have hx := r.state_L2 l hη n le_rfl
  have hxm := r.meas (t := n) le_rfl
  have hX : MemLp (fun q ↦ (X q:E)) 2 (P.prod μ) := hx.comp_fst μ
  have hU : MemLp (fun q ↦ (U q:E)) 2 (P.prod μ) := hu2.comp_fst μ
  have hY := r.extended_L2 l hη
  have hZ := l.second.comp_snd P
  have hi := l.observed_integrable (hxm.comp measurable_fst) (hu.comp measurable_fst) measurable_snd hZ hX hU
  have hmean : (∫ q : Ω × Z,loss (X q) q.2-loss (U q) q.2 ∂P.prod μ)=
      (∫ ω,populationRisk μ loss (W n ω) ∂P)-(∫ ω,populationRisk μ loss (u ω) ∂P) := by
    rw [integral_prod _ hi,← integral_sub (l.risk_integrable hxm hx) (l.risk_integrable hu hu2)]
    exact integral_congr_ae (.of_forall (fun ω ↦ integral_sub (l.integrable_at (W n ω)) (l.integrable_at (u ω))))
  have hd : Integrable (fun q ↦ ‖(X q:E)-U q‖^2-‖(Y q:E)-U q‖^2) (P.prod μ) :=
    (integrable_energy hX hU).sub (integrable_energy hY hU)
  have hz := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mp hZ
  have hp : ∀ q, 2*η*(loss (X q) q.2-loss (U q) q.2) ≤
      ‖(X q:E)-U q‖^2-‖(Y q:E)-U q‖^2+η^2*L q.2^2 := fun q ↦ by
    simpa only [X,Y,Function.comp_apply,extended_original r l hη le_rfl] using one_step hη (r.extended_step l hη q) (U q).2
  have h := integral_mono (hi.const_mul (2*η)) (hd.add (hz.const_mul (η^2))) hp
  simp only [Pi.add_apply,integral_const_mul] at h
  change (∫ q : Ω × Z,loss ((W n ∘ Prod.fst) q) q.2-loss ((u ∘ Prod.fst) q) q.2 ∂P.prod μ)=_ at hmean
  rw [hmean] at h
  rw [integral_add hd (hz.const_mul (η^2)),integral_sub (integrable_energy hX hU) (integrable_energy hY hU),
    integral_const_mul,integral_fun_snd (fun z ↦ L z^2)] at h
  simp only [X,U,Function.comp_apply] at h
  rw [integral_fun_fst (fun ω ↦ ‖(W n ω:E)-u ω‖^2)] at h
  simp only [probReal_univ,one_smul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM (sq_nonneg η)))

end LastIterate.Moments.Trajectory
