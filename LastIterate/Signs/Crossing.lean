module

public import LastIterate.Signs.Growth

/-! # First crossing for a scalar i.i.d. walk (`sign:win`)

All walks below have a finite product law. Conditioning on successive
coordinates is Fubini; induction implements the first-crossing argument,
without a regular conditional law or an assumption on the lower increment.
-/
public section
namespace LastIterate.Signs

open MeasureTheory Set
open scoped BigOperators

/-- Maximum of the prefix sums, including the empty prefix. -/
@[expose] noncomputable def walkPeak : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | k+1, u => max 0 (u 0 + walkPeak k (fun j ↦ u j.succ))

theorem walkPeak_nonneg (n : ℕ) (u : Fin n → ℝ) : 0 ≤ walkPeak n u := by
  cases n with
  | zero => exact le_rfl
  | succ k => exact le_max_left _ _

theorem sum_le_walkPeak (n : ℕ) (u : Fin n → ℝ) : (∑ i, u i) ≤ walkPeak n u := by
  induction n with
  | zero => simp [walkPeak]
  | succ k ih =>
    rw [Fin.sum_univ_succ, walkPeak]
    exact (add_le_add_right (ih (fun j ↦ u j.succ)) _).trans (le_max_right _ _)

private theorem peak_measurable (n : ℕ) : Measurable (walkPeak n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    exact measurable_const.max ((measurable_pi_apply 0).add
      (ih.comp (measurable_pi_iff.mpr (fun j ↦ measurable_pi_apply j.succ))))

private noncomputable def flag (b s : ℝ) := if b < s then (1 : ℝ) else 0

private theorem flag_meas {Ω : Type*} [MeasurableSpace Ω] {s : Ω → ℝ} (hs : Measurable s)
    (b : ℝ) : Measurable (fun ω ↦ flag b (s ω)) :=
  Measurable.ite (measurableSet_lt measurable_const hs) measurable_const measurable_const

private theorem flag_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s : Ω → ℝ} (hs : Measurable s) (b : ℝ) : Integrable (fun ω ↦ flag b (s ω)) P := by
  apply (integrable_const (1 : ℝ)).mono' (flag_meas hs b).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω ↦ by by_cases hb : b < s ω <;> simp [flag, hb])

/-- Actual probability of crossing b starting at x within n dates. -/
@[expose] noncomputable def crossing (ν : Measure ℝ) (n : ℕ) (x b : ℝ) :=
  (rows ν n).real {u | b < x + walkPeak n u}

private theorem crossing_integral (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (x b : ℝ) :
    crossing ν n x b = ∫ u, flag b (x + walkPeak n u) ∂rows ν n := by
  have hs : MeasurableSet {u | b < x + walkPeak n u} :=
    measurableSet_lt measurable_const (measurable_const.add (peak_measurable n))
  simpa only [crossing, flag, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
    (integral_indicator_one (μ := rows ν n) hs).symm

private theorem crossing_measurable (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (b : ℝ) :
    Measurable (fun x ↦ crossing ν n x b) := by
  simp_rw [crossing_integral]
  have hm := flag_meas (measurable_fst.add ((peak_measurable n).comp measurable_snd)) b
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem crossing_int (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (x b : ℝ) :
    Integrable (fun t ↦ crossing ν n (x+t) b) ν := by
  apply (integrable_const (1 : ℝ)).mono' (((crossing_measurable ν n b).comp
    (measurable_const.add measurable_id)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  change ‖(rows ν n).real {u | b < x+t+walkPeak n u}‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- Split the first coordinate from the independent tail. -/
private theorem head_tail_integral {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ}
    {f : ℝ × (Fin n → ℝ) → ℝ} (hf : Integrable f (ν.prod (rows ν n))) :
    (∫ u, f (u 0, fun j : Fin n ↦ u j.succ) ∂rows ν (n+1)) =
      ∫ t, ∫ u, f (t,u) ∂rows ν n ∂ν := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ν) 0).integral_comp' f
  have hsplit : ∀ u : Fin (n+1) → ℝ, (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0) u =
      (u 0, fun j : Fin n ↦ u j.succ) := by intro u; ext <;> simp [Fin.tail]
  simpa only [hsplit] using he.trans (integral_prod _ hf)

theorem crossing_of_lt_start (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) {x b : ℝ} (hb : b < x) :
    crossing ν n x b = 1 := by
  have hs : {u | b < x + walkPeak n u} = univ := eq_univ_of_forall
    (fun u ↦ hb.trans_le (le_add_of_nonneg_right (walkPeak_nonneg n u)))
  simp [crossing, hs]

theorem crossing_succ (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) {x b : ℝ} (hx : x ≤ b) :
    crossing ν (n+1) x b = ∫ t, crossing ν n (x+t) b ∂ν := by
  simp_rw [crossing_integral]
  let f (p : ℝ × (Fin n → ℝ)) := flag b (x + p.1 + walkPeak n p.2)
  have hf : Integrable f (ν.prod (rows ν n)) := flag_int
    ((measurable_const.add measurable_fst).add ((peak_measurable n).comp measurable_snd)) b
  refine (integral_congr_ae (Filter.Eventually.of_forall (fun u ↦ ?_))).trans (head_tail_integral hf)
  dsimp only [walkPeak, f, flag]
  have he : b < x + max 0 (u 0 + walkPeak n (fun j ↦ u j.succ)) ↔
      b < x + u 0 + walkPeak n (fun j ↦ u j.succ) := by
    rw [add_max, add_zero, lt_max_iff, or_iff_right (not_lt.mpr hx), add_assoc]
  simp only [he]

/-- Expected positive terminal value when starting at x. -/
@[expose] noncomputable def positiveEnd (ν : Measure ℝ) (n : ℕ) (x : ℝ) :=
  ∫ u : Fin n → ℝ, max (x + ∑ i, u i) 0 ∂rows ν n

private theorem pos_int {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (n : ℕ) (x : ℝ) : Integrable (fun u : Fin n → ℝ ↦ max (x + ∑ i, u i) 0) (rows ν n) :=
  ((integrable_const x).add (sum_integrable hi n)).pos_part

private theorem pair_pos_int {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (n : ℕ) (x : ℝ) : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ max (x + p.1 + ∑ i, p.2 i) 0)
      (ν.prod (rows ν n)) := by
  have ht : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ p.1) (ν.prod (rows ν n)) :=
    measurePreserving_fst.integrable_comp_of_integrable hi
  have hu : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ ∑ i, p.2 i) (ν.prod (rows ν n)) :=
    measurePreserving_snd.integrable_comp_of_integrable (sum_integrable hi n)
  exact (((integrable_const x).add ht).add hu).pos_part

theorem positiveEnd_succ {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (n : ℕ) (x : ℝ) : positiveEnd ν (n+1) x = ∫ t, positiveEnd ν n (x+t) ∂ν := by
  simpa only [positiveEnd, Fin.sum_univ_succ, add_assoc] using head_tail_integral (pair_pos_int hi n x)

theorem le_positiveEnd {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) (n : ℕ) (x : ℝ) : x ≤ positiveEnd ν n x := by
  have he := integral_mono ((integrable_const x).add (sum_integrable hi n)) (pos_int hi n x)
    (fun u ↦ le_max_left (x + ∑ i, u i) 0)
  simpa only [positiveEnd, Pi.add_apply, integral_add (integrable_const x) (sum_integrable hi n),
    integral_const, probReal_univ, one_smul, sum_centered hi hc, add_zero] using he

theorem positiveEnd_zero_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) (n : ℕ) : positiveEnd ν n 0 = blockAbs ν n / 2 := by
  have hp (s : ℝ) : max s 0 = (s + |s|)/2 := by
    rcases le_total s 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  simp only [positiveEnd, zero_add, hp, integral_div, integral_add (sum_integrable hi n) (sum_integrable hi n).abs,
    sum_centered hi hc, zero_add, blockAbs]

/-- Finite-walk Doob maximal inequality for the nonnegative submartingale
of positive parts. The induction conditions on the first step until crossing. -/
theorem crossing_doob {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) (n : ℕ) (x b : ℝ) :
    b * crossing ν n x b ≤ positiveEnd ν n x := by
  induction n generalizing x with
  | zero =>
    by_cases h : b < x
    · rw [crossing_of_lt_start ν _ h, mul_one]
      exact h.le.trans (le_positiveEnd hi hc 0 x)
    · simp [crossing, walkPeak, h, positiveEnd]
  | succ n ih =>
    by_cases h : b < x
    · rw [crossing_of_lt_start ν _ h, mul_one]
      exact h.le.trans (le_positiveEnd hi hc _ x)
    · rw [crossing_succ ν _ (le_of_not_gt h), positiveEnd_succ hi, ← integral_const_mul]
      exact integral_mono ((crossing_int ν n x b).const_mul b) (pair_pos_int hi n x).integral_prod_left
        (fun t ↦ ih (x+t))

theorem crossing_half {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) {k n : ℕ} (hkn : k ≤ n) (ha : 0 < blockAbs ν n) :
    crossing ν k 0 (blockAbs ν n) ≤ 1/2 := by
  have he := crossing_doob hi hc k 0 (blockAbs ν n)
  rw [positiveEnd_zero_eq hi hc] at he
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [he, blockAbs_monotone ν hi hc hkn]

/-- On first crossing H, the overshoot is at most one. The unused
independent coordinates then cross an additional distance greater than a
with probability at most 1/2. Conditioning until that first crossing is a
finite induction, with no assumed independence at a random time. -/
theorem crossing_restart {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) (hb : ∀ᵐ t ∂ν, t ≤ (1 : ℝ))
    {N : ℕ} (ha : 0 < blockAbs ν N) (H : ℝ) {k : ℕ} (hk : k ≤ N) {x : ℝ} (hx : x ≤ H+1) :
    crossing ν k x (H + (blockAbs ν N + 1)) ≤ (1/2) * crossing ν k x H := by
  have after (l : ℕ) (hl : l ≤ N) (w : ℝ) (hw : w ≤ H+1) (hH : H < w) :
      crossing ν l w (H+(blockAbs ν N+1)) ≤ (1/2) * crossing ν l w H := by
    rw [crossing_of_lt_start ν _ hH, mul_one]
    apply le_trans _ (crossing_half hi hc hl ha)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro u hu
    change H + (blockAbs ν N + 1) < w + walkPeak l u at hu
    change blockAbs ν N < 0 + walkPeak l u
    linarith only [hu, hw]
  induction k generalizing x with
  | zero =>
    by_cases hc : H < x
    · exact after 0 hk x hx hc
    · have hh : ¬ H + (blockAbs ν N + 1) < x := by linarith
      simp [crossing, walkPeak, hc, hh]
  | succ k ih =>
    by_cases hH : H < x
    · exact after _ hk x hx hH
    · rw [crossing_succ ν _ (by linarith : x ≤ H+(blockAbs ν N+1)),
        crossing_succ ν _ (le_of_not_gt hH), ← integral_const_mul]
      apply integral_mono_ae (crossing_int _ _ _ _) ((crossing_int _ _ _ _).const_mul _)
      filter_upwards [hb] with t ht
      exact ih (Nat.le_of_succ_le hk) (by linarith)

/-- The geometric maximal tail in the proof of sign:win, including r=0. -/
theorem crossing_geometric {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) (hb : ∀ᵐ t ∂ν, t ≤ (1 : ℝ)) {n : ℕ}
    (ha : 0 < blockAbs ν n) (r : ℕ) :
    crossing ν n 0 ((r : ℝ) * (blockAbs ν n + 1)) ≤ (1/2 : ℝ)^r := by
  induction r with
  | zero => simpa only [crossing, Nat.cast_zero, pow_zero] using (measureReal_le_one (μ := rows ν n)
      (s := {u | (0 : ℝ) * (blockAbs ν n + 1) < 0 + walkPeak n u}))
  | succ r ih =>
    have hr := crossing_restart hi hc hb ha ((r : ℝ)*(blockAbs ν n+1)) (k := n) le_rfl
      (x := 0) (by positivity)
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ']
    exact hr.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end LastIterate.Signs
