module

public import LastIterate.Tracking.Foundation
public import LastIterate.MartingaleTail
import Mathlib.Tactic.Linarith

/-! Conditional tracking from a deterministic start against the canonical
population proximal trajectory. This module imposes no diameter bound. -/

public section
namespace LastIterate
open Set MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A deterministic shift of an arbitrary discrete filtration. -/
@[expose] def timeWindow (ℱ : Filtration ℕ mΩ) (s : ℕ) : Filtration ℕ mΩ where
  seq i := ℱ (s+i)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_left h _)
  le' i := ℱ.le (s+i)

private theorem tracking_recursion_tail {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (R X : ℕ → Ω → ℝ) {k : ℕ} (hk : 0 < k)
    {η a : ℝ} (hη : 0 < η) (ha : 4 ≤ a)
    (hR : ∀ i ≤ k, Measurable[ℱ i] (R i)) (hpos : ∀ i ≤ k, ∀ ω, 0 ≤ R i ω)
    (hzero : ∀ ω, R 0 ω = 0) (hX : ∀ i < k, Measurable[ℱ (i+1)] (X i))
    (hint : ∀ i < k, Integrable (X i) P) (hcen : ∀ i < k, P[X i | ℱ i] =ᵐ[P] 0)
    (hB : ∀ i < k, ∀ᵐ ω ∂P, |X i ω| ≤ 4*η*(R i ω+η))
    (hrec : ∀ i < k, ∀ᵐ ω ∂P, (R (i+1) ω)^2 ≤ (R i ω)^2+η^2+X i ω) :
    P[({ω | ∃ j ≤ k, a*η*sqrt k ≤ R j ω}.indicator (fun _ ↦ (1:ℝ))) | ℱ 0] ≤ᵐ[P]
      fun _ ↦ exp (-(9/512)*a^2) := by
  let L := a*η*sqrt k
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hroot : 1 ≤ sqrt (k:ℝ) := (Real.one_le_sqrt).mpr hk'
  have hηL : 4*η ≤ L := by
    exact (mul_le_mul_of_nonneg_right ha hη.le).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) hη.le) hroot)
  have hL : 0 < L := by linarith
  have heq : L^2 = a^2*η^2*k := by
    dsimp [L]
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  have hpen : 16*((k:ℝ)*η^2) ≤ L^2 := by
    rw [heq]
    nlinarith [mul_nonneg (show 0 ≤ a^2-16 by nlinarith) (show 0 ≤ η^2*(k:ℝ) by positivity)]
  have hgap : (3/4)*L*(L+η) ≤ L^2-0-k*η^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hηL hL.le]
  have hexp : -((L^2-0-k*η^2)^2)/(2*(k:ℝ)*(4*η*(L+η))^2) ≤ -(9/512)*a^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hs := pow_le_pow_left₀ (show 0 ≤ (3/4)*L*(L+η) by positivity) hgap 2
    nlinarith [show L^2*(L+η)^2 = a^2*η^2*k*(L+η)^2 by rw [heq]]
  let V := fun i ω ↦ (R i ω)^2
  have he := condExp_azuma_first_exit ℱ (m := ℱ 0) le_rfl V X hk (b := 4*η*(L+η))
    (by positivity) (sq_nonneg η) ((show 0 ≤ (3/4)*L*(L+η) by positivity).trans hgap)
    (fun i hi ↦ (hR i hi).pow_const 2)
    (Filter.Eventually.of_forall fun ω ↦ by simp [V, hzero ω])
    hX hint hcen (fun i hi ↦ (hB i hi).mono fun ω hh hpre ↦ by
      have h := hpre i le_rfl
      change (R i ω)^2 < L^2 at h
      have hri : R i ω ≤ L := by nlinarith [hpos i hi.le ω]
      exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left hri η) (by positivity)))
    (fun i hi ↦ (hrec i hi).mono (fun _ hh _ ↦ hh))
  have hevent : {ω | ∃ j ≤ k, a*η*sqrt k ≤ R j ω} = {ω | ∃ j ≤ k, L^2 ≤ V j ω} := by
    ext ω
    constructor
    · rintro ⟨j, hj, hh⟩
      exact ⟨j, hj, pow_le_pow_left₀ hL.le hh 2⟩
    · rintro ⟨j, hj, hh⟩
      refine ⟨j, hj, ?_⟩
      change L^2 ≤ (R j ω)^2 at hh
      change L ≤ R j ω
      nlinarith [hpos j hj ω]
  rw [hevent]
  exact he.trans (Filter.Eventually.of_forall fun _ ↦ exp_le_exp.mpr hexp)

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η a : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- The canonical comparator and time indices used in the event are exposed
so that the same event can later be pasted across bounded stopping cells. -/
@[expose] noncomputable def trackingEvent (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (s k : ℕ) (a : ℝ) : Set Ω :=
  {ω | ∃ j ≤ k, a*η*sqrt k ≤ ‖(W (s+j) ω:E) - o.feasibleOrbit hη j (W s ω)‖}

theorem FiniteSampleRun.tracking_fixed_window
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) (ha : 4 ≤ a)
    {s k : ℕ} (hk : 0 < k) (hn : s+k ≤ n) :
    P[(trackingEvent o hη W s k a).indicator (fun _ ↦ (1:ℝ)) | run.filtration s] ≤ᵐ[P]
      fun _ ↦ exp (-(9/512)*a^2) := by
  let ℱ := timeWindow run.filtration s
  let Q (i : ℕ) (ω : Ω) := o.feasibleOrbit hη i (W s ω)
  let R (i : ℕ) (ω : Ω) := ‖(W (s+i) ω:E) - Q i ω‖
  let B (i : ℕ) (ω : Ω) := loss (W (s+i) ω) (z (s+i) ω) - loss (Q (i+1) ω) (z (s+i) ω)
  let D (i : ℕ) (ω : Ω) := populationRisk μ loss (W (s+i) ω) - populationRisk μ loss (Q (i+1) ω)
  let X (i : ℕ) := (2*η) • (D i-B i)
  have hW (i) (hi : i ≤ k) : Measurable[ℱ i] (W (s+i)) := run.adapted _ (by omega)
  have hQ (i j) : Measurable[ℱ j] (Q i) :=
    ((o.feasibleOrbit_measurable hη i).comp (run.adapted s (by omega))).mono
      (run.filtration.mono (Nat.le_add_right s j)) le_rfl
  have hR (i) (hi : i ≤ k) : Measurable[ℱ i] (R i) := by
    let _ : MeasurableSpace Ω := ℱ i
    exact ((measurable_subtype_coe.comp (hW i hi)).sub (measurable_subtype_coe.comp (hQ i i))).norm
  have hQstep (i) (ω) : ‖(Q (i+1) ω:E)-Q i ω‖ ≤ η := by
    simpa [Q] using o.feasibleOrbit_step_le hη (by norm_num : (0:ℝ) ≤ 1)
      (fun _ hx _ hy ↦ p.abs_risk_sub_le hx hy) i (W s ω)
  have hzero (ω) : R 0 ω = 0 := by simp [R, Q, ProxObjective.feasibleOrbit]
  have hd (i) (ω) : ‖(W (s+i) ω:E)-Q (i+1) ω‖ ≤ R i ω + η := by
    have h := norm_sub_le_norm_sub_add_norm_sub (W (s+i) ω:E) (Q i ω:E) (Q (i+1) ω:E)
    rw [norm_sub_rev (Q i ω:E) (Q (i+1) ω:E)] at h
    exact h.trans (add_le_add_right (hQstep i ω) _)
  have hbound (i) (hi : i ≤ k) : ∀ᵐ ω ∂P, R i ω ≤ 2*i*η := by
    filter_upwards [run.steps] with ω hω
    induction i with
    | zero => simp [hzero]
    | succ i ih =>
      have hWi := hω.motion hη.le (by norm_num) (show s+i < n by omega) (W (s+i) ω).2
      have ht := norm_sub_le_norm_sub_add_norm_sub (W (s+i+1) ω:E) (W (s+i) ω:E) (Q (i+1) ω:E)
      change ‖(W (s+i+1) ω:E)-Q (i+1) ω‖ ≤ _
      rw [Nat.cast_succ]
      linarith only [hWi, ht, hd i ω, ih (by omega)]
  have hcent (i) (hi : i < k) : Integrable (D i-B i) P ∧ P[D i-B i | ℱ i] =ᵐ[P] 0 := by
    let j : Fin n := ⟨s+i, by omega⟩
    apply p.predictable_comparison_centered (by norm_num) (ℱ.le i) _ _ (hW i hi.le)
      (hQ (i+1) i) (run.observed j) (run.fresh_indep j) (run.law j)
      (M := 2*i*η+η)
    exact (hbound i hi.le).mono fun ω hh ↦ (hd i ω).trans (add_le_add_left hh η)
  have hRm : Measurable (fun v : H ↦ populationRisk μ loss v) :=
    (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith (by norm_num)).continuousOn).measurable
  have hXm (i) (hi : i < k) : Measurable[ℱ (i+1)] (X i) := by
    let j : Fin n := ⟨s+i, by omega⟩
    have hw := (hW i hi.le).mono (ℱ.mono (Nat.le_succ i)) le_rfl
    have hq := hQ (i+1) (i+1)
    have hz := run.sample_measurable_succ j
    exact measurable_const.mul (((hRm.comp hw).sub (hRm.comp hq)).sub
      ((p.joint_measurable.comp (hw.prodMk hz)).sub (p.joint_measurable.comp (hq.prodMk hz))))
  have hXc (i) (hi : i < k) : P[X i | ℱ i] =ᵐ[P] 0 := by
    apply (condExp_smul (μ := P) (2*η) (D i-B i) _).trans
    filter_upwards [(hcent i hi).2] with ω he
    simp only [Pi.smul_apply, he, Pi.zero_apply, smul_zero]
  have hB (i) (_ : i < k) : ∀ᵐ ω ∂P, |X i ω| ≤ 4*η*(R i ω+η) := by
    apply Filter.Eventually.of_forall
    intro ω
    have hp := p.abs_risk_sub_le (W (s+i) ω).2 (Q (i+1) ω).2
    have hl := p.sample_lipschitz _ (W (s+i) ω).2 _ (Q (i+1) ω).2 (z (s+i) ω)
    have hx := abs_sub (D i ω) (B i ω)
    have hdb : |D i ω - B i ω| ≤ 2*(R i ω+η) := by
      dsimp [D, B] at hx ⊢
      linarith only [hp, hl, hx, hd i ω]
    change |(2*η)*(D i ω-B i ω)| ≤ _
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hη)]
    exact (mul_le_mul_of_nonneg_left hdb (by positivity : 0 ≤ 2*η)).trans_eq (by ring)
  have hstep (i) (hi : i < k) : ∀ᵐ ω ∂P, (R (i+1) ω)^2 ≤ (R i ω)^2+η^2+X i ω := by
    filter_upwards [run.steps] with ω hh
    have h := hh (s+i) (by omega) _ (Q (i+1) ω).2
    simp only [one_pow, mul_one] at h
    have hq : IsExactProx H (populationRisk μ loss) η (Q i ω) (Q (i+1) ω) :=
      o.prox_spec hη (Q i ω)
    exact tracking_compare_step (f := fun v ↦ loss v (z (s+i) ω)) (w' := W (s+i+1) ω) hη
      (W (s+i) ω).2 o.convex hq h
  simpa only [ℱ, timeWindow, Nat.add_zero, trackingEvent, R, Q] using tracking_recursion_tail ℱ R X hk hη ha hR
    (fun _ _ _ ↦ norm_nonneg _) hzero hXm (fun i hi ↦ (hcent i hi).1.smul _) hXc hB hstep

end LastIterate
