module
public import LastIterate.Scalar.FiniteChain
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.Linarith

/-! Conditional Hoeffding on the finite product; repeated Fubini is
conditioning on the current state and one fresh draw. The summands
need not be independent (they depend on previous states). -/
@[expose] public section
namespace LastIterate.Scalar.Chain
open Set MeasureTheory ProbabilityTheory Real
variable {S Z : Type*}
def total (T : S → Z → S) (f : S → Z → ℝ) : (n : ℕ) → S → (Fin n → Z) → ℝ
  | 0,_,_ => 0
  | n+1,x,z => f x (z 0) + total T f n (T x (z 0)) (fun i ↦ z i.succ)

theorem total_abs {T : S → Z → S} {f : S → Z → ℝ} {C : ℝ} (hb : ∀ x z,|f x z|≤C)
    (n : ℕ) (x : S) (z : Fin n → Z) : |total T f n x z|≤n*C := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    calc _ ≤ |f x (z 0)|+|total T f n (T x (z 0)) (fun i ↦ z i.succ)| := abs_add_le .. 
         _ ≤ C+n*C := add_le_add (hb ..) (ih ..)
         _ = _ := by push_cast; ring

variable [MeasurableSpace S] [MeasurableSpace Z] {T : S → Z → S} {f : S → Z → ℝ}
theorem total_meas (hT : Measurable (fun q : S × Z ↦ T q.1 q.2))
    (hf : Measurable (fun q : S × Z ↦ f q.1 q.2)) (n : ℕ) :
    Measurable (fun q : S × (Fin n → Z) ↦ total T f n q.1 q.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hp : Measurable (fun q : S × (Fin (n+1) → Z) ↦ (q.1,q.2 0)) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    exact (hf.comp hp).add (ih.comp ((hT.comp hp).prodMk (Measurable.of_eval fun i : Fin n ↦ (measurable_pi_apply i.succ).comp measurable_snd)))

variable (μ : Measure Z) [IsProbabilityMeasure μ]
theorem total_mgf {B C : ℝ} (hT : Measurable (fun q : S × Z ↦ T q.1 q.2))
    (hf : Measurable (fun q : S × Z ↦ f q.1 q.2)) (hb : ∀ x z, |f x z|≤C) {s : ℝ} (hs : 0≤s)
    (hmgf : ∀ x, (∫ z,exp (s*f x z) ∂μ) ≤ exp ((s*B)^2/2)) (n : ℕ) (x : S) :
    (∫ z,exp (s*total T f n x z) ∂law μ n) ≤ exp (n*(s*B)^2/2) := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    let g (q : Z × (Fin n → Z)) := exp (s*(f x q.1+total T f n (T x q.1) q.2))
    have htx : Measurable (fun q : Z × (Fin n → Z) ↦ T x q.1) := hT.comp (measurable_const.prodMk measurable_fst)
    have hfx : Measurable (fun q : Z × (Fin n → Z) ↦ f x q.1) := hf.comp (measurable_const.prodMk measurable_fst)
    have hg : Measurable g := (measurable_const.mul (hfx.add ((total_meas hT hf n).comp (htx.prodMk measurable_snd)))).exp
    have hgI : Integrable g (μ.prod (law μ n)) := (integrable_const (exp (s*(C+n*C)))).mono'
      hg.aestronglyMeasurable (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans (hb ..))
          ((le_abs_self _).trans (total_abs hb ..))) hs))
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).integral_comp' g
    have heq (z : Fin (n+1) → Z) : (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) 0) z = (z 0,fun i : Fin n ↦ z i.succ) := by
      ext <;> simp [Fin.tail]
    have hfi : Integrable (fun t ↦ exp (s*f x t)) μ :=
      (integrable_const (exp (s*C))).mono' ((measurable_const.mul (hf.comp (measurable_const.prodMk measurable_id))).exp).aestronglyMeasurable
        (.of_forall fun t ↦ by
          rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
          exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb x t)) hs))
    calc _ = ∫ t,∫ z,g (t,z) ∂law μ n ∂μ := by simpa only [heq,g,total] using he.trans (integral_prod _ hgI)
         _ ≤ ∫ t,exp (s*f x t)*exp (n*(s*B)^2/2) ∂μ := by
           apply integral_mono hgI.integral_prod_left (hfi.mul_const _)
           intro t; simp only [g,mul_add,exp_add,integral_const_mul]
           exact mul_le_mul_of_nonneg_left (ih _) (exp_nonneg _)
         _ ≤ exp ((s*B)^2/2)*exp (n*(s*B)^2/2) := by
           rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (hmgf x) (exp_nonneg _)
         _ = _ := by rw [← exp_add]; congr 1; push_cast; ring

theorem total_hoeffding {B C : ℝ} (hT : Measurable (fun q : S × Z ↦ T q.1 q.2))
    (hf : Measurable (fun q : S × Z ↦ f q.1 q.2)) (hb : ∀ x z, |f x z|≤C) (hB : 0<B)
    (hmgf : ∀ x s, 0≤s → (∫ z,exp (s*f x z) ∂μ) ≤ exp ((s*B)^2/2)) {n : ℕ} (hn : 0<n) (x : S)
    {r : ℝ} (hr : 0≤r) : (law μ n).real {z | r≤total T f n x z} ≤ exp (-r^2/(2*n*B^2)) := by
  let s := r/(n*B^2)
  have hs : 0≤s := by dsimp [s]; positivity
  have hN : (n:ℝ)≠0 := by positivity
  let g := fun z ↦ exp (s*total T f n x z)
  have hg : Measurable g := (measurable_const.mul ((total_meas hT hf n).comp (measurable_const.prodMk measurable_id))).exp
  have hgI : Integrable g (law μ n) := (integrable_const (exp (s*(n*C)))).mono' hg.aestronglyMeasurable
    (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (total_abs hb n x z)) hs))
  have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall fun z ↦ exp_nonneg (s*total T f n x z)) hgI (exp (s*r))
  have hsub : (law μ n).real {z | r≤total T f n x z} ≤ (law μ n).real {z | exp (s*r) ≤ g z} :=
    measureReal_mono (fun _ h ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs))
  have hM := total_mgf μ hT hf hb hs (fun v ↦ hmgf v s hs) n x
  apply (mul_le_mul_iff_right₀ (exp_pos (s*r))).mp
  refine (mul_le_mul_of_nonneg_left hsub (exp_nonneg _)).trans (hmark.trans (hM.trans_eq ?_))
  rw [← exp_add]; congr 1; dsimp [s]; field_simp [hN,hB.ne']; ring

end LastIterate.Scalar.Chain
