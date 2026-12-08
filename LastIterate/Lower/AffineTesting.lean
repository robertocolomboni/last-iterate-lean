module

public import LastIterate.Lower.SmallStep
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Positivity

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/

public section
namespace LastIterate.AffineTesting
open MeasureTheory Set
open scoped BigOperators

abbrev Bias := Icc (-1 : ℝ) 1

def flip (r : Bias) : Bias := ⟨-r.val, by constructor <;> linarith [r.2.1,r.2.2]⟩

noncomputable def weight (r : Bias) (b : Bool) : ℝ := if b then (1+r.val)/2 else (1-r.val)/2

theorem weight_nonneg (r : Bias) (b : Bool) : 0 ≤ weight r b := by
  cases b <;> simp [weight] <;> linarith [r.2.1,r.2.2]

noncomputable def law (r : Bias) : Measure Bool :=
  ENNReal.ofReal (weight r true) • Measure.dirac true +
  ENNReal.ofReal (weight r false) • Measure.dirac false

instance (r : Bias) : IsProbabilityMeasure (law r) where
  measure_univ := by
    simp only [law, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (weight_nonneg r true) (weight_nonneg r false)]
    convert ENNReal.ofReal_one using 2
    simp [weight]
    ring

theorem law_atom (r : Bias) (b : Bool) : (law r).real {b} = weight r b := by
  cases b <;> simp [measureReal_def, law, Measure.dirac_apply' _ (measurableSet_singleton _),
    ENNReal.toReal_ofReal (weight_nonneg _ _)]

noncomputable abbrev sample (r : Bias) (n : ℕ) := Measure.pi (fun _ : Fin n ↦ law r)

theorem sample_atom (r : Bias) {n : ℕ} (x : Fin n → Bool) :
    (sample r n).real {x} = ∏ i, weight r (x i) := by
  simp only [sample,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ ↦ law_atom r (x i))

/-- Hellinger affinity of the full n-observation product measures, squared. -/
theorem affinity (r : Bias) (n : ℕ) :
    (∑ x : Fin n → Bool, Real.sqrt ((sample r n).real {x} * (sample (flip r) n).real {x}))^2 =
      (1-r.val^2)^n := by
  have hs (b : Bool) : weight r b * weight (flip r) b = (1-r.val^2)/4 := by
    cases b <;> simp [weight,flip] <;> ring
  have hu : 0 ≤ (1-r.val^2)/4 := by
    rw [← hs true]; exact mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
  have ha (x : Fin n → Bool) : (sample r n).real {x} * (sample (flip r) n).real {x} =
      ((1-r.val^2)/4)^n := by
    simp only [sample_atom,← Finset.prod_mul_distrib,hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp only [ha,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul, Nat.cast_pow,Nat.cast_ofNat,mul_pow, Real.sq_sqrt (pow_nonneg hu n)]
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
  congr 1
  ring

theorem product_affinity (r : Bias) (n : ℕ) :
    (∑ x : Fin n → Bool, Real.sqrt ((sample r n).real {x} * (sample (flip r) n).real {x})) =
      (Real.sqrt (1-r.val^2))^n := by
  have hp₁ : 0 ≤ 1+r.val := by linarith [r.2.1]
  have hp₂ : 0 ≤ 1-r.val := by linarith [r.2.2]
  have hr : 0 ≤ 1-r.val^2 := by nlinarith [mul_nonneg hp₁ hp₂]
  have heq := affinity r n
  have hp : ((Real.sqrt (1-r.val^2))^n)^2 = (1-r.val^2)^n := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hr]
  exact (sq_eq_sq₀ (Finset.sum_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)) (by positivity)).mp (heq.trans hp.symm)

theorem totalVariation_eq {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    (∑ x, |p x - q x|)/2 = 1 - ∑ x, min (p x) (q x) := by
  have h (x : X) : |p x-q x| = p x+q x-2*min (p x) (q x) := by
    rcases le_total (p x) (q x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hp,hq]
  ring

/-- Cauchy–Schwarz on the pointwise lesser and greater masses. Since their
sums are 1-TV and 1+TV, this also proves the stated total variation bound. -/
theorem finite_testing {X : Type*} [Fintype X] (p q t : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (ht : ∀ x, t x ∈ Icc (0:ℝ) 1) :
    let a := ∑ x, Real.sqrt (p x*q x)
    let v := 1 - ∑ x, min (p x) (q x)
    v ≤ Real.sqrt (1-a^2) ∧ a^2/4 ≤ max (∑ x, p x*t x) (∑ x, q x*(1-t x)) := by
  dsimp only
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun x ↦ min (p x) (q x)) (g := fun x ↦ max (p x) (q x))
    (r := fun x ↦ Real.sqrt (p x*q x)) (fun x _ ↦ le_min (hp x) (hq x))
    (fun x _ ↦ (hp x).trans (le_max_left ..)) (fun x _ ↦ by
      rw [Real.sq_sqrt (mul_nonneg (hp x) (hq x))]
      rcases le_total (p x) (q x) with h|h <;> simp [h, mul_comm])
  have hsum : (∑ x, min (p x) (q x)) + (∑ x, max (p x) (q x)) = 2 := by
    rw [← Finset.sum_add_distrib]; simp only [min_add_max,Finset.sum_add_distrib,hp1,hq1]; norm_num
  have hs₀ : 0 ≤ ∑ x, min (p x) (q x) := Finset.sum_nonneg fun x _ ↦ le_min (hp x) (hq x)
  have herr : (∑ x, min (p x) (q x)) ≤ (∑ x, p x*t x) + (∑ x, q x*(1-t x)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    calc min (p x) (q x) = min (p x) (q x)*t x + min (p x) (q x)*(1-t x) := by ring
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) (ht x).1)
                        (mul_le_mul_of_nonneg_right (min_le_right ..) (sub_nonneg.mpr (ht x).2))
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [mul_eq_mul_left_iff.mp (congrArg (fun y : ℝ ↦ (∑ x, min (p x) (q x))*y) hsum)]
  · have hb : (∑ x, min (p x) (q x))*(∑ x, max (p x) (q x)) ≤ (∑ x, min (p x) (q x))*2 :=
      mul_le_mul_of_nonneg_left (by linarith) hs₀
    linarith only [hcs,hb,herr,le_max_left (∑ x, p x*t x) (∑ x, q x*(1-t x)),
      le_max_right (∑ x, p x*t x) (∑ x, q x*(1-t x))]

theorem seeded_probability {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X]
    (ν : Measure U) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (E : Set (U × X)) (hE : MeasurableSet E) :
    (ν.prod μ).real E = ∑ x, μ.real {x} * ν.real ((fun u ↦ (u,x)) ⁻¹' E) := by
  rw [measureReal_def,Measure.prod_apply_symm hE,lintegral_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    rw [ENNReal.toReal_mul,mul_comm]
    rfl
  · exact fun x _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

theorem product_totalVariation (r : Bias) (n : ℕ) :
    (∑ x : Fin n → Bool, |(sample r n).real {x} - (sample (flip r) n).real {x}|)/2 ≤
      Real.sqrt (1-(1-r.val^2)^n) := by
  let p (x : Fin n → Bool) := (sample r n).real {x}
  let q (x : Fin n → Bool) := (sample (flip r) n).real {x}
  have hp : ∑ x, p x = 1 := by simp [p]
  have hq : ∑ x, q x = 1 := by simp [q]
  change (∑ x, |p x-q x|)/2 ≤ _
  rw [totalVariation_eq p q hp hq]
  have ht := (finite_testing p q (fun _ ↦ 0) (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
    hp hq (fun _ ↦ ⟨le_rfl,zero_le_one⟩)).1
  simpa only [p,q,affinity] using ht

/-- E is any joint sample-and-seed decision region; in particular the
decision cannot separately choose its common seed law under each bias. -/
theorem seeded_testing {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (r : Bias) (n : ℕ) (E : Set (U × (Fin n → Bool))) (hE : MeasurableSet E) :
    (1-r.val^2)^n/4 ≤ max ((ν.prod (sample r n)).real E) ((ν.prod (sample (flip r) n)).real Eᶜ) := by
  classical
  let t (x : Fin n → Bool) := ν.real ((fun u ↦ (u,x)) ⁻¹' E)
  have h := (finite_testing (fun x ↦ (sample r n).real {x})
    (fun x ↦ (sample (flip r) n).real {x}) t (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
    (by simp) (by simp) (fun x ↦ ⟨measureReal_nonneg,by
      exact (measureReal_mono (μ:=ν) (subset_univ ((fun u ↦ (u,x)) ⁻¹' E))).trans_eq probReal_univ⟩)).2
  rw [affinity] at h
  rw [seeded_probability _ _ E hE,seeded_probability _ _ Eᶜ hE.compl]
  have hh (x : Fin n → Bool) : ν.real ((fun u ↦ (u,x)) ⁻¹' Eᶜ) = 1-t x :=
    probReal_compl_eq_one_sub (hE.preimage (measurable_id.prodMk measurable_const))
  simpa only [hh,t] using h

/-- The specific separation chosen in the manuscript. -/
noncomputable def separation (n : ℕ) (δ : ℝ) := min 1 (Real.sqrt (Real.log (1/δ)/n))/4

theorem separation_bounds (n : ℕ) (δ : ℝ) : 0 ≤ separation n δ ∧ separation n δ ≤ 1/4 := by
  unfold separation
  exact ⟨div_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (by norm_num),
    div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)⟩

noncomputable def chosen (n : ℕ) (δ : ℝ) : Bias :=
  ⟨separation n δ, by constructor <;> linarith [(separation_bounds n δ).1,(separation_bounds n δ).2]⟩

private theorem log_constants : Real.log (4:ℝ) = 2*Real.log 2 ∧
    Real.log (8:ℝ) = 3*Real.log 2 ∧ 1/2 ≤ Real.log 2 := by
  refine ⟨?_,?_,?_⟩
  · convert Real.log_pow (2:ℝ) 2 using 1; norm_num
  · convert Real.log_pow (2:ℝ) 3 using 1; norm_num
  · convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num

theorem log_inverse_lower {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/8) :
    Real.log 8 ≤ Real.log (1/δ) := by
  exact Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith))

theorem separation_pos {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hd : δ ≤ 1/8) :
    0 < separation n δ := by
  have hl := (Real.log_pos (by norm_num : (1:ℝ)<8)).trans_le (log_inverse_lower hδ hd)
  exact div_pos (lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hl (by exact_mod_cast hn)))) (by norm_num)

theorem chosen_error_strict {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hd : δ ≤ 1/8) :
    δ < (1-(chosen n δ).val^2)^n/4 := by
  let r := separation n δ
  let L := Real.log (1/δ)
  have hr : 0 ≤ r := (separation_bounds ..).1
  have hr' : r ≤ 1/4 := (separation_bounds ..).2
  have hu : r^2 ≤ 1/2 := by nlinarith [mul_self_le_mul_self hr hr']
  have h1 : 0 < 1-r^2 := by linarith
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h8 : Real.log 8 ≤ L := log_inverse_lower hδ hd
  obtain ⟨h4,h₈,h2⟩ := log_constants
  have hL : 0 ≤ L := by linarith
  have hs : 4*r ≤ Real.sqrt (L/n) := by
    dsimp [r,L,separation]; linarith only [min_le_right (1:ℝ) (Real.sqrt (Real.log (1/δ)/n))]
  have hs' := mul_self_le_mul_self (by positivity : 0 ≤ 4*r) hs
  rw [← sq,← sq,Real.sq_sqrt (div_nonneg hL hn'.le)] at hs'
  have hy := (le_div_iff₀ hn').mp hs'
  have hl : -(2*r^2) ≤ Real.log (1-r^2) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos h1)
    have hi : 1/(1-r^2) ≤ 1+2*r^2 := by
      apply (div_le_iff₀ h1).mpr
      nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-2*r^2 by linarith)]
    rw [inv_eq_one_div]
    linarith
  have hlogδ : Real.log δ = -L := by simp [L]
  change δ < (1-r^2)^n/4
  apply (Real.log_lt_log_iff hδ (by positivity)).mp
  rw [Real.log_div (pow_ne_zero _ h1.ne') (by norm_num),Real.log_pow,hlogδ]
  nlinarith only [mul_le_mul_of_nonneg_left hl hn'.le,hy,h4,h₈,h2,h8]

/-- Replace log(1/δ) by the paper's log(e/δ), losing at most a factor two. -/
theorem separation_rate {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hd : δ ≤ 1/8) :
    min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))/8 ≤ separation n δ := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨_,h₈,h2⟩ := log_constants
  have h8 := log_inverse_lower hδ hd
  let L := Real.log (1/δ)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have he : Real.log (Real.exp 1/δ) = 1 + L := by
    simp [L,Real.log_div (Real.exp_ne_zero _) hδ.ne',sub_eq_add_neg]
  have hz : Real.sqrt ((1+L)/n) ≤ 2 * Real.sqrt (L/n) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ L/n)]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  rw [he]
  change _ ≤ min 1 (Real.sqrt (L/n))/4
  rcases le_total 1 (Real.sqrt (L/n)) with h|h
  · rw [min_eq_left h]; linarith only [min_le_left (1:ℝ) (Real.sqrt ((1+L)/n))]
  · rw [min_eq_right h]; linarith only [min_le_right (1:ℝ) (Real.sqrt ((1+L)/n)),hz]

end LastIterate.AffineTesting
