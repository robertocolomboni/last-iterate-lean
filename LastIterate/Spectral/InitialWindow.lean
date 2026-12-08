module
public import LastIterate.Spectral.Fixed
public import LastIterate.Spectral.Profile
public import LastIterate.Spectral.LossUnits
/-! Use the interval estimate with s=0, h=n, l=1. Both endpoint
comparisons retain the exact constants 1/2 from the source. -/
@[expose] public section
namespace LastIterate.Spectral
open Set Filter Real MeasureTheory ProbabilityTheory Signs Refinement
universe u v
def ZeroCut (C : ℝ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (_ : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (_ : 0<η) (_ : 0<d) (_ : 0<n),
    ∀ᵐ w ∂P,P[value o η W n 1|run.filtration 0] w-value o η W 0 (n+1) w≤η*C*profile d (log ((n:ℝ)+1))
variable {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
  {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {G η D C : ℝ} {seed : InitialInformation Ω}
  {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
theorem zero_cut : ZeroCut.{u,v} cutConstant := by
  intro Ω Z mΩ mZ d n H μ hμ loss P hP η seed W z x₀ run p o hη hd hn
  simpa only [zero_add,Nat.cast_add,Nat.cast_one,div_one] using
    spectral_fixed run p o hη hd (s:=0) (h:=n) (l:=1) hn Nat.zero_lt_one (by omega)

theorem terminal_gap_cap (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hη : 0<η) (hG : 0<G) (hc : IsClosed H)
    (ha : ∃ u∈H,IsMinOn (populationRisk μ loss) H u) (hdist : Metric.infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D) :
    let X := fun w ↦ excessRisk H μ loss (W n w)
    Integrable X P ∧ (∫ w,X w ∂P)≤D*G+n*η*G^2 := by
  intro X
  have hb : ∀ᵐ w ∂P, X w≤D*G+n*η*G^2 := by
    filter_upwards [run.steps,run.initial] with w hs hi
    exact hs.population_excess_cap p hη.le hG.le (fun i _ ↦ (W i w).2) hc ha (hi ▸ hdist) le_rfl
  have hm : Measurable (fun v : H ↦ populationRisk μ loss v) :=
    p.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hmX := (hm.comp ((run.adapted n le_rfl).mono (run.filtration.le n) le_rfl)).sub_const (optimalRisk H μ loss)
  have hi : Integrable X P := Integrable.of_bound hmX.aestronglyMeasurable _ (hb.mono fun w h ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (excessRisk_nonneg (W n w).2 ha)];exact h)
  exact ⟨hi,(integral_mono_ae hi (integrable_const _) hb).trans_eq (by simp)⟩

theorem window_terminal (hcut : ZeroCut.{u,v} C)
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hH : Convex ℝ H) (hc : IsClosed H)
    (ha : ∃ u∈H,IsMinOn (populationRisk μ loss) H u) (hD : Metric.infDist (x₀:RowVector d) (riskMinimizers H μ loss)≤D)
    (hd : 0<d) (hn : 0<n) :
    (∫ w,excessRisk H μ loss (W n w) ∂P) ≤
      D^2/(2*((n:ℝ)+1)*η)+η/2+η*C*profile d (log ((n:ℝ)+1)) := by
  let o := p.proxObjective zero_le_one hH hc
  let F := populationRisk μ loss
  let star := optimalRisk H μ loss
  obtain ⟨a,ha',hda⟩ := p.exists_minimizer_dist_le zero_le_one hc ha hD
  let X := fun w ↦ excessRisk H μ loss (W n w)
  let Y := value o η W n 1
  let S := D^2/(2*((n:ℝ)+1)*η)
  let J := η*C*profile d (log ((n:ℝ)+1))
  have hyi : Integrable Y P := value_integrable run p o hη le_rfl Nat.zero_lt_one
  have hxi := (terminal_gap_cap run p hη zero_lt_one hc ha hD).1
  have hentry : ∀ᵐ w ∂P,value o η W 0 (n+1) w ≤ star+S := by
    filter_upwards [run.initial] with w hw
    have ht : 0<η*((n:ℝ)+1) := by positivity
    simp only [value,hw,Nat.cast_add,Nat.cast_one,envelopeAt,dite_eq_left ht]
    apply (moreau_test o ht x₀ ha'.1).trans
    rw [ha'.2];apply add_le_add (le_refl _)
    change _≤D^2/(2*((n:ℝ)+1)*η)
    rw [show 2*((n:ℝ)+1)*η=2*(η*((n:ℝ)+1)) by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hda 2) (by positivity)
  have hy : (∫ w,Y w ∂P)≤star+S+J := by
    have h := hcut run p o hη hd hn
    have huu : P[Y|run.filtration 0]≤ᵐ[P] (fun _ ↦ star+S+J) := by
      filter_upwards [h,hentry] with w hw hw'
      change P[Y|run.filtration 0] w-_≤J at hw
      linarith only [hw,hw']
    have hh := integral_mono_ae integrable_condExp (integrable_const _) huu
    simpa only [integral_condExp (run.filtration.le 0),integral_const,probReal_univ,one_smul] using hh
  have hpoint (w) : X w ≤ Y w+(η/2-star) := by
    let a := o.prox η hη (W n w)
    let r := ‖(W n w:RowVector d)-a‖
    have hl : F (W n w)-F a≤r := (le_abs_self _).trans (by
      simpa only [one_mul] using p.abs_risk_sub_le (W n w).2 (o.prox_spec hη (W n w)).1)
    have hq : r≤r^2/(2*η)+η/2 := by
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0<2*η)).mp
      field_simp;nlinarith only [sq_nonneg (r-η)]
    simp only [Y,value,Nat.cast_one,mul_one,envelopeAt,dite_eq_left hη,moreau,o.proxDisplacement_eq hη]
    change F (W n w)-star≤F a+r^2/(2*η)+(η/2-star)
    linarith only [hl,hq]
  have he := integral_mono hxi (hyi.add (integrable_const (η/2-star))) hpoint
  change (∫ w,X w ∂P) ≤ ∫ w,Y w+(η/2-star) ∂P at he
  rw [integral_add hyi (integrable_const _),integral_const,probReal_univ,one_smul] at he
  change (∫ w,X w ∂P)≤S+η/2+J
  linarith only [he,hy]
end LastIterate.Spectral
