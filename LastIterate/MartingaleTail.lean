module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concentration for predictable stopping of bounded martingale differences

The proof uses conditional expectation directly, without assuming a regular
conditional probability on the underlying sample space.
-/

public section

namespace LastIterate

open Set Filter MeasureTheory Real

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

private theorem exp_affine_envelope {b x : ℝ} (hb : 0 < b) (hx : |x| ≤ b) (t : ℝ) :
    exp (t * x) ≤ cosh (t*b) + ((exp (t*b) - exp (-(t*b))) / (2*b)) * x := by
  let a := (b+x)/(2*b)
  let c := (b-x)/(2*b)
  have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  have hc : 0 ≤ c := div_nonneg (by linarith [(abs_le.mp hx).2]) (by positivity)
  have hac : a + c = 1 := by dsimp [a, c]; field_simp; ring
  have h := convexOn_exp.2 (mem_univ (t*b)) (mem_univ (-(t*b))) ha hc hac
  simp only [smul_eq_mul] at h
  have he : a * (t*b) + c * -(t*b) = t*x := by dsimp [a, c]; field_simp; ring
  rw [he] at h
  refine h.trans_eq ?_
  rw [Real.cosh_eq]
  dsimp [a, c]
  field_simp
  ring

private theorem bounded_integrable {X : Ω → ℝ} (hX : Measurable X)
    {B : ℝ} (hB : ∀ᵐ ω ∂P, |X ω| ≤ B) : Integrable X P :=
  (integrable_const B).mono' hX.aestronglyMeasurable hB

private theorem bounded_exp_integrable {X : Ω → ℝ} (hX : Measurable X)
    {B : ℝ} (hB : ∀ᵐ ω ∂P, |X ω| ≤ B) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * X ω)) P := by
  apply bounded_integrable ((measurable_const.mul hX).exp) (B := exp (|t| * B))
  filter_upwards [hB] with ω hω
  rw [abs_of_pos (exp_pos _), exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul t _).trans_le (mul_le_mul_of_nonneg_left hω (abs_nonneg t)))

/-- Conditional Hoeffding for a centered real increment in [-b,b]. The
underlying probability space and history σ-algebra are wholly arbitrary. -/
theorem condExp_exp_le_of_bounded_centered (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hX : Measurable X) (hcenter : P[X | m] =ᵐ[P] 0) {b : ℝ} (hb : 0 < b)
    (hB : ∀ᵐ ω ∂P, |X ω| ≤ b) (t : ℝ) :
    P[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[P] fun _ ↦ exp ((t*b)^2/2) := by
  let k := (exp (t*b) - exp (-(t*b))) / (2*b)
  let c : Ω → ℝ := fun _ ↦ cosh (t*b)
  have hi := bounded_integrable hX hB
  have hci : Integrable c P := integrable_const _
  have hki : Integrable (k • X) P := hi.smul k
  have hle : (fun ω ↦ exp (t * X ω)) ≤ᵐ[P] c + k • X :=
    hB.mono fun _ hω ↦ exp_affine_envelope hb hω t
  have hmono := condExp_mono (m := m) (bounded_exp_integrable hX hB t) (hci.add hki) hle
  have hconst : P[c | m] = c := condExp_const hm _
  filter_upwards [hmono, condExp_add hci hki m, condExp_smul (μ := P) k X m, hcenter]
    with ω h₁ h₂ h₃ h₄
  rw [h₂, Pi.add_apply, hconst, h₃, Pi.smul_apply, h₄, Pi.zero_apply, smul_zero, add_zero] at h₁
  exact h₁.trans (cosh_le_exp_half_sq _)

omit [IsProbabilityMeasure P] in
/-- A history-measurable mask preserves conditional centering. Only the
increments *before* stopping must obey the deterministic bound. -/
theorem condExp_stopped_increment_zero {X : Ω → ℝ} (hX : Integrable X P)
    {s : Set Ω} (hs : MeasurableSet[m] s) (hcenter : P[X | m] =ᵐ[P] 0) :
    P[s.indicator X | m] =ᵐ[P] 0 := by
  refine (condExp_indicator hX hs).trans ?_
  filter_upwards [hcenter] with ω hω
  by_cases hh : ω ∈ s <;> simp [hh, hω]

/-- Prefix after n increments; X i is observed at date i+1. -/
@[expose] def incrementSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω

private theorem sum_hist_measurable (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i)) :
    Measurable[ℱ n] (incrementSum X n) :=
  Finset.measurable_sum _ fun i hi ↦ (hX i (Finset.mem_range.mp hi)).mono
    (ℱ.mono (Finset.mem_range.mp hi)) le_rfl

omit [IsProbabilityMeasure P] in
private theorem sum_abs_bound (X : ℕ → Ω → ℝ) (n : ℕ) {b : ℝ}
    (hX : ∀ i < n, ∀ᵐ ω ∂P, |X i ω| ≤ b) :
    ∀ᵐ ω ∂P, |incrementSum X n ω| ≤ n*b := by
  induction n with
  | zero => simp [incrementSum]
  | succ n ih =>
    filter_upwards [ih (fun i hi ↦ hX i (by omega)), hX n (by omega)] with ω hp hn
    change |∑ i ∈ Finset.range (n+1), X i ω| ≤ _
    rw [Finset.sum_range_succ]
    exact (abs_add_le _ _).trans ((add_le_add hp hn).trans_eq (by push_cast; ring))

/-- Tensorization in time of one-step conditional exponential bounds. The
integrability envelope B may exceed the sharp sub-Gaussian parameter b. -/
theorem condExp_exp_incrementSum_le_of_mgf (ℱ : Filtration ℕ mΩ) (hm : m ≤ ℱ 0)
    (X : ℕ → Ω → ℝ) (n : ℕ) {b B : ℝ}
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i))
    (hB : ∀ i < n, ∀ᵐ ω ∂P, |X i ω| ≤ B)
    (hmgf : ∀ i < n, ∀ t : ℝ, P[fun ω ↦ exp (t * X i ω) | ℱ i] ≤ᵐ[P]
      fun _ ↦ exp ((t*b)^2/2)) (t : ℝ) :
    P[fun ω ↦ exp (t * incrementSum X n ω) | m] ≤ᵐ[P]
      fun _ ↦ exp ((n : ℝ) * ((t*b)^2/2)) := by
  have hmΩ := hm.trans (ℱ.le 0)
  induction n with
  | zero =>
    simp [incrementSum, condExp_const hmΩ]
    exact Filter.EventuallyLE.rfl
  | succ n ih =>
    let A : Ω → ℝ := fun ω ↦ exp (t * incrementSum X n ω)
    let Y : Ω → ℝ := fun ω ↦ exp (t * X n ω)
    let C := exp ((t*b)^2/2)
    have hSm := sum_hist_measurable ℱ X n (fun i hi ↦ hX i (by omega))
    have hAm : Measurable[ℱ n] A := (measurable_const.mul hSm).exp
    have hAi : Integrable A P := bounded_exp_integrable (hSm.mono (ℱ.le n) le_rfl)
      (sum_abs_bound _ _ (fun i hi ↦ hB i (by omega))) t
    have hXm := (hX n (by omega)).mono (ℱ.le _) le_rfl
    have hYi : Integrable Y P := bounded_exp_integrable hXm (hB n (by omega)) t
    have he : (fun ω ↦ exp (t * incrementSum X (n+1) ω)) = A * Y := by
      funext ω
      simp [A, Y, incrementSum, Finset.sum_range_succ, mul_add, exp_add]
    have hAYi : Integrable (A * Y) P := he ▸ bounded_exp_integrable
      ((sum_hist_measurable ℱ X (n+1) hX).mono (ℱ.le _) le_rfl) (sum_abs_bound _ _ hB) t
    have hp := condExp_mul_of_stronglyMeasurable_left (μ := P) hAm.stronglyMeasurable hAYi hYi
    have h1 := hmgf n (by omega) t
    have hs : P[A * Y | ℱ n] ≤ᵐ[P] C • A := by
      filter_upwards [hp, h1] with ω hω h1ω
      rw [hω]
      exact (mul_le_mul_of_nonneg_left h1ω (exp_pos _).le).trans_eq (mul_comm _ _)
    have hl := condExp_mono (m := m) integrable_condExp (hAi.smul C) hs
    have htower := condExp_condExp_of_le (f := A * Y) (μ := P) (hm.trans (ℱ.mono (Nat.zero_le n))) (ℱ.le n)
    have hi := ih (fun i hi ↦ hX i (by omega)) (fun i hi ↦ hB i (by omega))
      (fun i hi ↦ hmgf i (by omega))
    rw [he]
    filter_upwards [hl, htower, condExp_smul (μ := P) C A m, hi] with ω h₁ h₂ h₃ h₄
    rw [h₂, h₃] at h₁
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₄ (exp_pos _).le).trans_eq ?_)
    rw [← exp_add]
    congr 1
    push_cast
    ring

/-- Conditional exponential moment of a prefix of bounded centered increments. -/
theorem condExp_exp_incrementSum_le (ℱ : Filtration ℕ mΩ) (hm : m ≤ ℱ 0)
    (X : ℕ → Ω → ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b)
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i))
    (hcenter : ∀ i < n, P[X i | ℱ i] =ᵐ[P] 0)
    (hB : ∀ i < n, ∀ᵐ ω ∂P, |X i ω| ≤ b) (t : ℝ) :
    P[fun ω ↦ exp (t * incrementSum X n ω) | m] ≤ᵐ[P]
      fun _ ↦ exp ((n : ℝ) * ((t*b)^2/2)) :=
  condExp_exp_incrementSum_le_of_mgf ℱ hm X n hX hB (fun i hi ↦
    condExp_exp_le_of_bounded_centered (ℱ.le i) ((hX i hi).mono (ℱ.le _) le_rfl)
      (hcenter i hi) hb (hB i hi)) t

/-- Conditional Chernoff bound from one-step MGF bounds, separately from
the almost-sure absolute bound used only to prove integrability. -/
theorem condExp_azuma_terminal_of_mgf (ℱ : Filtration ℕ mΩ) (hm : m ≤ ℱ 0)
    (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) {b B : ℝ} (hb : 0 < b)
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i))
    (hB : ∀ i < n, ∀ᵐ ω ∂P, |X i ω| ≤ B)
    (hmgf : ∀ i < n, ∀ t : ℝ, P[fun ω ↦ exp (t * X i ω) | ℱ i] ≤ᵐ[P]
      fun _ ↦ exp ((t*b)^2/2)) {r : ℝ} (hr : 0 ≤ r) :
    P[({ω | r ≤ incrementSum X n ω}.indicator (fun _ ↦ (1 : ℝ))) | m] ≤ᵐ[P]
      fun _ ↦ exp (-(r^2)/(2*n*b^2)) := by
  let t := r / (n*b^2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let Y : Ω → ℝ := fun ω ↦ exp (t * incrementSum X n ω)
  let s := {ω | r ≤ incrementSum X n ω}
  have hSm := (sum_hist_measurable ℱ X n hX).mono (ℱ.le n) le_rfl
  have hs : MeasurableSet s := measurableSet_le measurable_const hSm
  have hI : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const _).indicator hs
  have hY : Integrable Y P := bounded_exp_integrable hSm (sum_abs_bound X n hB) t
  have hmaj : s.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[P] (exp (-(t*r))) • Y := by
    apply Filter.Eventually.of_forall
    intro ω
    change _ ≤ exp (-(t*r)) * exp (t * incrementSum X n ω)
    rw [← exp_add]
    by_cases h : ω ∈ s
    · rw [indicator_of_mem h]
      apply Real.one_le_exp_iff.mpr
      have := mul_le_mul_of_nonneg_left (show r ≤ incrementSum X n ω from h) ht
      linarith
    · rw [indicator_of_notMem h]
      exact (exp_pos _).le
  have h₁ := condExp_mono (m := m) hI (hY.smul _) hmaj
  have h₂ := condExp_smul (μ := P) (exp (-(t*r))) Y m
  have h₃ := condExp_exp_incrementSum_le_of_mgf ℱ hm X n hX hB hmgf t
  filter_upwards [h₁, h₂, h₃] with ω hω₁ hω₂ hω₃
  rw [hω₂] at hω₁
  refine hω₁.trans ((mul_le_mul_of_nonneg_left hω₃ (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]
  congr 1
  have hn' : (n:ℝ) ≠ 0 := by positivity
  dsimp [t]
  field_simp [hb.ne', hn']
  ring

/-- Conditional one-sided Azuma bound at a fixed terminal date. Conditional
probability is expressed as the conditional expectation of the event indicator. -/
theorem condExp_azuma_terminal (ℱ : Filtration ℕ mΩ) (hm : m ≤ ℱ 0)
    (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i))
    (hcenter : ∀ i < n, P[X i | ℱ i] =ᵐ[P] 0)
    (hB : ∀ i < n, ∀ᵐ ω ∂P, |X i ω| ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    P[({ω | r ≤ incrementSum X n ω}.indicator (fun _ ↦ (1 : ℝ))) | m] ≤ᵐ[P]
      fun _ ↦ exp (-(r^2)/(2*n*b^2)) :=
  condExp_azuma_terminal_of_mgf ℱ hm X hn hb hX hB (fun i hi ↦
    condExp_exp_le_of_bounded_centered (ℱ.le i) ((hX i hi).mono (ℱ.le _) le_rfl)
      (hcenter i hi) hb (hB i hi)) hr

/-- Stopping at any predictable mask. This applies to the first exit of a
possibly unbounded adapted trajectory: the raw differences need a bound on
the continuing event only. The start and terminal dates here are deterministic. -/
theorem condExp_azuma_stopped (ℱ : Filtration ℕ mΩ) (hm : m ≤ ℱ 0)
    (X : ℕ → Ω → ℝ) (active : ℕ → Set Ω) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    (hact : ∀ i < n, MeasurableSet[ℱ i] (active i))
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i)) (hint : ∀ i < n, Integrable (X i) P)
    (hcenter : ∀ i < n, P[X i | ℱ i] =ᵐ[P] 0)
    (hB : ∀ i < n, ∀ᵐ ω ∂P, ω ∈ active i → |X i ω| ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    P[({ω | r ≤ incrementSum (fun i ↦ (active i).indicator (X i)) n ω}.indicator
      (fun _ ↦ (1 : ℝ))) | m] ≤ᵐ[P] fun _ ↦ exp (-(r^2)/(2*n*b^2)) := by
  apply condExp_azuma_terminal ℱ hm _ hn hb _ _ _ hr
  · intro i hi
    exact (hX i hi).indicator (ℱ.mono (Nat.le_succ i) _ (hact i hi))
  · intro i hi
    exact condExp_stopped_increment_zero (hint i hi) (hact i hi) (hcenter i hi)
  · intro i hi
    filter_upwards [hB i hi] with ω hω
    by_cases hh : ω ∈ active i
    · simpa [hh] using hω hh
    · simpa [hh] using hb.le

private def beforeExit (V : ℕ → Ω → ℝ) (L : ℝ) (i : ℕ) : Set Ω :=
  {ω | ∀ j ≤ i, V j ω < L}

private theorem measurable_beforeExit (ℱ : Filtration ℕ mΩ) (V : ℕ → Ω → ℝ) (L : ℝ) (i : ℕ)
    (hV : ∀ j ≤ i, Measurable[ℱ j] (V j)) : MeasurableSet[ℱ i] (beforeExit V L i) := by
  have hs : beforeExit V L i = ⋂ j ∈ Finset.range (i+1), {ω | V j ω < L} := by
    ext ω
    simp [beforeExit]
  rw [hs]
  apply Finset.measurableSet_biInter
  intro j hj
  have hji : j ≤ i := by simpa using hj
  exact measurableSet_lt ((hV j hji).mono (ℱ.mono hji) le_rfl) measurable_const

omit mΩ in
private theorem exit_forces_stopped_sum (V X : ℕ → Ω → ℝ) {d c L : ℝ} (n : ℕ) (ω : Ω)
    (hc : 0 ≤ c) (hinit : V 0 ω ≤ d)
    (hstep : ∀ i < n, ω ∈ beforeExit V L i → V (i+1) ω ≤ V i ω + c + X i ω)
    (hexit : ∃ j ≤ n, L ≤ V j ω) :
    L-d-n*c ≤ incrementSum (fun i ↦ (beforeExit V L i).indicator (X i)) n ω := by
  classical
  let k := Nat.find hexit
  have hk : k ≤ n ∧ L ≤ V k ω := Nat.find_spec hexit
  let Y := fun i ↦ (beforeExit V L i).indicator (X i)
  have hbefore {i} (hi : i < k) : ω ∈ beforeExit V L i := by
    intro j hj
    exact lt_of_not_ge fun he ↦ (Nat.find_min hexit (lt_of_le_of_lt hj hi)) ⟨by omega, he⟩
  have hafter {i} (hi : k ≤ i) : ω ∉ beforeExit V L i := fun hh ↦ (hh k hi).not_ge hk.2
  have hpre (j : ℕ) (hj : j ≤ k) : V j ω ≤ d + j*c + incrementSum Y j ω := by
    induction j with
    | zero => simpa [incrementSum] using hinit
    | succ j ih =>
      have hjk : j < k := by omega
      have hs := hstep j (by omega) (hbefore hjk)
      have hp := ih (by omega)
      have hrec : incrementSum Y (j+1) ω = incrementSum Y j ω + X j ω := by
        simp [incrementSum, Y, Finset.sum_range_succ, hbefore hjk]
      rw [hrec, Nat.cast_succ]
      linarith
  have hfreeze (j : ℕ) (hj : k ≤ j) : incrementSum Y j ω = incrementSum Y k ω := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      simpa [incrementSum, Y, Finset.sum_range_succ, hafter hj] using ih
  change L-d-n*c ≤ incrementSum Y n ω
  rw [hfreeze n hk.1]
  have hmul := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ (n:ℝ) by exact_mod_cast hk.1) hc
  linarith [hpre k le_rfl, hk.2]

/-- **Conditional maximal stopped Azuma with drift.** If a scalar process
can increase by at most c + X i while below L, the event that it ever reaches
L through date n has Gaussian probability conditional on the starting
history. No bound on X after that exit, or on V itself, is assumed. -/
theorem condExp_azuma_first_exit (ℱ : Filtration ℕ mΩ) (hm : m ≤ ℱ 0)
    (V X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {c d L : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ L-d-n*c)
    (hV : ∀ i ≤ n, Measurable[ℱ i] (V i)) (hinit : ∀ᵐ ω ∂P, V 0 ω ≤ d)
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i)) (hint : ∀ i < n, Integrable (X i) P)
    (hcenter : ∀ i < n, P[X i | ℱ i] =ᵐ[P] 0)
    (hB : ∀ i < n, ∀ᵐ ω ∂P, (∀ j ≤ i, V j ω < L) → |X i ω| ≤ b)
    (hstep : ∀ i < n, ∀ᵐ ω ∂P, (∀ j ≤ i, V j ω < L) → V (i+1) ω ≤ V i ω + c + X i ω) :
    P[({ω | ∃ j ≤ n, L ≤ V j ω}.indicator (fun _ ↦ (1 : ℝ))) | m] ≤ᵐ[P]
      fun _ ↦ exp (-((L-d-n*c)^2)/(2*n*b^2)) := by
  let Y := fun i ↦ (beforeExit V L i).indicator (X i)
  have hs (i) (hi : i < n) := measurable_beforeExit ℱ V L i (fun j hj ↦ hV j (by omega))
  have hYm (i) (hi : i < n) : Measurable[ℱ (i+1)] (Y i) :=
    (hX i hi).indicator (ℱ.mono (Nat.le_succ i) _ (hs i hi))
  have hhit : MeasurableSet {ω | ∃ j ≤ n, L ≤ V j ω} := by
    have he : {ω | ∃ j ≤ n, L ≤ V j ω} = ⋃ j ∈ Finset.range (n+1), {ω | L ≤ V j ω} := by
      ext ω
      simp
    rw [he]
    apply Finset.measurableSet_biUnion
    intro j hj
    exact measurableSet_le measurable_const ((hV j (by simpa using hj)).mono (ℱ.le j) le_rfl)
  have htarget : MeasurableSet {ω | L-d-n*c ≤ incrementSum Y n ω} :=
    measurableSet_le measurable_const ((sum_hist_measurable ℱ Y n hYm).mono (ℱ.le n) le_rfl)
  refine (condExp_mono (m := m) ((integrable_const (1:ℝ)).indicator hhit)
    ((integrable_const (1:ℝ)).indicator htarget) ?_).trans
    (condExp_azuma_stopped ℱ hm X (beforeExit V L) hn hb hs hX hint hcenter hB hr)
  have hall : ∀ᵐ ω ∂P, ∀ i < n, ω ∈ beforeExit V L i → V (i+1) ω ≤ V i ω + c + X i ω := by
    exact ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun hi ↦ hstep i hi
  filter_upwards [hinit, hall] with ω h₀ hω
  by_cases hx : ∃ j ≤ n, L ≤ V j ω
  · have ht := exit_forces_stopped_sum V X n ω hc h₀ hω hx
    rw [indicator_of_mem (show ω ∈ {w | ∃ j ≤ n, L ≤ V j w} from hx),
        indicator_of_mem (show ω ∈ {w | L-d-n*c ≤ incrementSum Y n w} from ht)]
  · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte]
    split <;> norm_num

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
theorem condExp_trajectory_excursion (ℱ : Filtration ℕ mΩ) (hm : m ≤ ℱ 0)
    (R X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) {q D a : ℝ} (hq : 0 < q)
    (hD : 0 ≤ D) (ha : 2 ≤ a) (hR : ∀ i ≤ n, Measurable[ℱ i] (R i))
    (hnonneg : ∀ i ≤ n, ∀ ω, 0 ≤ R i ω) (hinit : ∀ᵐ ω ∂P, R 0 ω ≤ D)
    (hX : ∀ i < n, Measurable[ℱ (i+1)] (X i)) (hint : ∀ i < n, Integrable (X i) P)
    (hcenter : ∀ i < n, P[X i | ℱ i] =ᵐ[P] 0)
    (hB : ∀ i < n, ∀ᵐ ω ∂P, |X i ω| ≤ 4*q*(R i ω))
    (hstep : ∀ i < n, ∀ᵐ ω ∂P, (R (i+1) ω)^2 ≤ (R i ω)^2 + q^2 + X i ω) :
    P[({ω | ∃ j ≤ n, D + a*q*sqrt n ≤ R j ω}.indicator (fun _ ↦ (1 : ℝ))) | m] ≤ᵐ[P]
      fun _ ↦ exp (-(9/512)*a^2) := by
  let s := a*q*sqrt n
  let L := D+s
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < s := by dsimp [s]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hq' : 0 < 4*q*L := by positivity
  have hs2 : s^2 = a^2*q^2*n := by
    dsimp [s]
    rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le]
  have hpen : 4*((n:ℝ)*q^2) ≤ s^2 := by
    rw [hs2]
    nlinarith [mul_nonneg (show 0 ≤ a^2-4 by nlinarith) (show 0 ≤ q^2*(n:ℝ) by positivity)]
  have hgap : (3/4)*s*L ≤ L^2-D^2-n*q^2 := by
    dsimp [L]
    nlinarith [mul_nonneg hD hs.le]
  have hexp : -((L^2-D^2-n*q^2)^2)/(2*(n:ℝ)*(4*q*L)^2) ≤ -(9/512)*a^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hsquare := pow_le_pow_left₀ (show 0 ≤ (3/4)*s*L by positivity) hgap 2
    nlinarith [show s^2*L^2 = a^2*q^2*n*L^2 by rw [hs2]]
  let V := fun i ω ↦ (R i ω)^2
  have he := condExp_azuma_first_exit ℱ hm V X hn hq' (sq_nonneg q)
    ((show 0 ≤ (3/4)*s*L by positivity).trans hgap) (fun i hi ↦ (hR i hi).pow_const 2)
    (hinit.mono fun ω hh ↦ pow_le_pow_left₀ (hnonneg 0 (by omega) ω) hh 2)
    hX hint hcenter (fun i hi ↦ (hB i hi).mono fun ω hh hpre ↦ by
      have h := hpre i le_rfl
      change (R i ω)^2 < L^2 at h
      have hri : R i ω ≤ L := by nlinarith [hnonneg i hi.le ω]
      exact hh.trans (mul_le_mul_of_nonneg_left hri (by positivity)))
    (fun i hi ↦ (hstep i hi).mono (fun _ hh _ ↦ hh))
  have hevent : {ω | ∃ j ≤ n, D+a*q*sqrt n ≤ R j ω} = {ω | ∃ j ≤ n, L^2 ≤ V j ω} := by
    ext ω
    constructor
    · rintro ⟨j, hj, hh⟩
      exact ⟨j, hj, pow_le_pow_left₀ hL.le hh 2⟩
    · rintro ⟨j, hj, hh⟩
      refine ⟨j, hj, ?_⟩
      change L^2 ≤ (R j ω)^2 at hh
      change L ≤ R j ω
      nlinarith [hnonneg j hj ω]
  rw [hevent]
  exact he.trans (Filter.Eventually.of_forall fun _ ↦ exp_le_exp.mpr hexp)

end LastIterate
