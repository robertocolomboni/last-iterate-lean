module

public import LastIterate.Signs.Products
import Mathlib.MeasureTheory.Order.Lattice

/-! # Independent reference copies for an augmented row (`sign:rows`) -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
variable {M : ℕ} [NeZero M]

/-- Independent reference copies from the law of this row. -/
@[expose] noncomputable def referenceLaw (μ : Measure E) (M : ℕ) : Measure (Fin M → E) :=
  Measure.pi (fun _ : Fin M ↦ μ)

instance (μ : Measure E) [IsProbabilityMeasure μ] (M : ℕ) :
    IsProbabilityMeasure (referenceLaw μ M) := by unfold referenceLaw; infer_instance

/-- Maximum of the absolute scores of the M reference copies. -/
@[expose] noncomputable def referenceMax (F : E → ℝ) (y : Fin M → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |F (y j)|)

theorem measurable_referenceMax {F : E → ℝ} (hF : Measurable F) :
    Measurable (referenceMax (M := M) F) := by
  have h := Finset.measurable_sup' (s := Finset.univ) (α := ℝ) (δ := Fin M → E)
    Finset.univ_nonempty (fun j _ ↦ continuous_abs.measurable.comp (hF.comp (measurable_pi_apply j)))
  convert h using 1
  funext y
  exact (Finset.sup'_apply Finset.univ_nonempty (fun (j : Fin M) (x : Fin M → E) ↦ |F (x j)|) y).symm

/-- Choose a strictly positive number of copies from p alone. -/
theorem exists_reference_count {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ M : ℕ, 0 < M ∧ (1-p)^M ≤ p/32 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1) (by linarith only [hp] : 1-p < 1)
  have he := (h.eventually_lt_const (by positivity : 0 < p/32)).and (eventually_gt_atTop 0)
  obtain ⟨n,hn,hpos⟩ := he.exists
  exact ⟨n,hpos,hn.le⟩

/-- The lower-tail estimate for H: all independent copies must miss the
one-sided success event. -/
theorem referenceMax_lower_tail {F : E → ℝ} (hF : Measurable F) {a p : ℝ}
    (hp : p ≤ μ.real {x | a ≤ F x}) :
    (referenceLaw μ M).real {y | referenceMax F y < a} ≤ (1-p)^M := by
  let A := {x | a ≤ F x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hF
  have hs : {y : Fin M → E | referenceMax F y < a} ⊆ Set.univ.pi (fun _ ↦ Aᶜ) := by
    intro y hy j _
    change ¬ a ≤ F (y j)
    apply not_le.mpr
    exact ((le_abs_self _).trans (Finset.le_sup' (fun j ↦ |F (y j)|) (Finset.mem_univ j))).trans_lt hy
  refine (measureReal_mono hs).trans ?_
  have he : (referenceLaw μ M).real (Set.univ.pi (fun _ ↦ Aᶜ)) = (μ.real Aᶜ)^M := by
    simp [measureReal_def, referenceLaw, Measure.pi_pi]
  rw [he]
  apply pow_le_pow_left₀ measureReal_nonneg
  rw [measureReal_compl hA, probReal_univ]
  linarith only [hp]

/-- The upper-tail estimate for H uses only the first absolute moment:
Markov for each reference coordinate followed by a union bound. -/
theorem referenceMax_upper_tail {F : E → ℝ} (hF : Measurable F) (hi : Integrable F μ)
    {B : ℝ} (hB : 0 < B) (ha : 0 < ∫ x, |F x| ∂μ) :
    (referenceLaw μ M).real {y | B*(∫ x, |F x| ∂μ) < referenceMax F y} ≤ M / B := by
  let a := ∫ x, |F x| ∂μ
  let A := {x | B*a ≤ |F x|}
  have hA : MeasurableSet A := measurableSet_le measurable_const (continuous_abs.measurable.comp hF)
  have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun x ↦ abs_nonneg (F x))) hi.abs (B*a)
  have hprob : μ.real A ≤ 1/B := by
    apply (le_div_iff₀ hB).mpr
    apply (mul_le_mul_iff_left₀ ha).mp
    change μ.real A * B * a ≤ 1 * a
    dsimp only [a, A] at hmark ⊢
    linarith only [hmark]
  have hs : {y : Fin M → E | B*a < referenceMax F y} ⊆ ⋃ j : Fin M, (fun y ↦ y j) ⁻¹' A := by
    intro y hy
    change B*a < Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |F (y j)|) at hy
    obtain ⟨j, _, hj⟩ := (Finset.lt_sup'_iff _).mp hy
    exact Set.mem_iUnion.mpr ⟨j,hj.le⟩
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have he (j : Fin M) : (referenceLaw μ M).real ((fun y ↦ y j) ⁻¹' A) = μ.real A :=
    (measurePreserving_eval (fun _ : Fin M ↦ μ) j).measureReal_preimage hA.nullMeasurableSet
  simpa [he, div_eq_mul_inv] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun j _ ↦ (he j).le.trans hprob))

/-- The first source probability claim: an original row, augmented with M
independent references of its own law, passes with probability >=15p/16.
B=16M/p, theta=gamma/B as in the manuscript. -/
theorem augmented_row_pass_probability {F : E → ℝ} (hF : Measurable F) (hi : Integrable F μ)
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 ≤ γ) (ha : 0 < ∫ x, |F x| ∂μ)
    (hsuccess : p ≤ μ.real {x | γ*(∫ s, |F s| ∂μ) ≤ F x}) :
    let B := 16*(M : ℝ)/p
    (15*p)/16 ≤ (μ.prod (referenceLaw μ M)).real
      {z | (γ/B) * referenceMax F z.2 ≤ F z.1} := by
  let B := 16*(M : ℝ)/p
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hB : 0 < B := by dsimp [B]; positivity
  let a := ∫ s, |F s| ∂μ
  let A := {x | γ*a ≤ F x}
  let D := {y : Fin M → E | B*a < referenceMax F y}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (measurable_referenceMax hF)
  have hbad : (referenceLaw μ M).real D ≤ p/16 := by
    apply (referenceMax_upper_tail hF hi hB ha).trans
    change (M : ℝ)/(16*M/p) ≤ p/16
    apply le_of_eq
    field_simp
  have hprod : A ×ˢ Dᶜ ⊆ {z | (γ/B) * referenceMax F z.2 ≤ F z.1} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hy' : referenceMax F y ≤ B*a := le_of_not_gt hy
    calc
      _ ≤ (γ/B)*(B*a) := mul_le_mul_of_nonneg_left hy' (div_nonneg hγ hB.le)
      _ = γ*a := by field_simp
      _ ≤ _ := hx
  apply le_trans _ (measureReal_mono hprod)
  rw [measureReal_prod_prod, measureReal_compl hD, probReal_univ]
  have hA1 : μ.real A ≤ 1 := measureReal_le_one
  have hnon := measureReal_nonneg (μ := referenceLaw μ M) (s := D)
  nlinarith only [hsuccess, hbad, mul_nonneg (sub_nonneg.mpr hA1) hnon]

end LastIterate.Signs
