module

public import LastIterate.Signs.Envelope
public import Mathlib.Data.Sym.Card
public import Mathlib.Probability.Independence.Integration

/-! # The symmetric tensor estimate in the proof of `sign:products`

Coordinates of degree-s symmetric tensors are indexed by multisets of s
coordinate indices. This realizes the pairing with a pure tensor v^⊗s by
collecting like monomials in the product of projections.
-/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {q : ℕ}

private def wordClass (f : ι → Fin q) : Sym (Fin q) (Fintype.card ι) :=
  ⟨Finset.univ.val.map f, by simp⟩

private def monomial (v : Fin q → ℝ) (t : Sym (Fin q) (Fintype.card ι)) : ℝ :=
  (t.val.map v).prod

private noncomputable def symCoeff (y : ι → Fin q → ℝ) (t : Sym (Fin q) (Fintype.card ι)) : ℝ := by
  classical
  exact ∑ f : {f : ι → Fin q // wordClass f = t}, ∏ i, y i (f.val i)

/-- Pairing the symmetric coefficient tensor with v^⊗s is the product of
the s linear projections, not just an upper bound on that product. -/
private theorem symCoeff_identity (v : Fin q → ℝ) (y : ι → Fin q → ℝ) :
    ∏ i, (∑ j, v j * y i j) = ∑ t, monomial v t * symCoeff y t := by
  classical
  rw [Fintype.prod_sum]
  rw [← Fintype.sum_fiberwise (wordClass (ι := ι) (q := q))
    (fun f ↦ ∏ i, v (f i) * y i (f i))]
  apply Finset.sum_congr rfl
  intro t _
  rw [symCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib]
  congr 1
  refine Eq.trans ?_ (congrArg (monomial v) f.property)
  simp only [monomial, wordClass, Multiset.map_map, Finset.prod, Function.comp_def]

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independent rows with integrable separate factors have integrable
product, even when their laws and factors vary from row to row. -/
theorem independent_product_integrable {Y : ι → Ω → E} (hI : iIndepFun Y P)
    (hY : ∀ i, AEMeasurable (Y i) P) (f : ι → E → ℝ) (hf : ∀ i, Measurable (f i))
    (hint : ∀ i, Integrable (fun ω ↦ f i (Y i ω)) P) :
    Integrable (fun ω ↦ ∏ i, f i (Y i ω)) P := by
  let μ (i : ι) := P.map (Y i)
  let _ (i : ι) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (hY i)).mpr inferInstance
  have hi (i : ι) : Integrable (f i) (μ i) :=
    (integrable_map_measure (hf i).aestronglyMeasurable (hY i)).mpr (hint i)
  have hp := Integrable.fintype_prod hi
  rw [← hI.map_fun_eq_pi_map hY] at hp
  exact hp.comp_aemeasurable (AEMeasurable.of_eval hY)

/-- A single measurable envelope for all products of s linear projections.
Its integral is bounded by the dimension of the degree-s symmetric tensors.
There is no identical-law requirement or assumption on higher moments. -/
theorem symmetric_product_envelope {Y : ι → Ω → E} (hI : iIndepFun Y P)
    (hY : ∀ i, AEMeasurable (Y i) P) (C : Fin q → E → ℝ) (hC : ∀ j, Measurable (C j))
    (hint : ∀ i j, Integrable (fun ω ↦ C j (Y i ω)) P) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧ Integrable Z P ∧
      (∫ ω, Z ω ∂P) ≤ (q + Fintype.card ι - 1).choose (Fintype.card ι) ∧
      ∀ᵐ ω ∂P, ∀ v : Fin q → ℝ, (∏ i, |∑ j, v j * C j (Y i ω)|) ≤
        (∏ i, ∫ s, |∑ j, v j * C j (Y i s)| ∂P) * Z ω := by
  classical
  let T (t : Sym (Fin q) (Fintype.card ι)) (ω : Ω) :=
    symCoeff (fun i j ↦ C j (Y i ω)) t
  have hT (t) : Integrable (T t) P := by
    apply integrable_finsetSum
    intro f _
    exact independent_product_integrable hI hY (fun i ↦ C (f.val i))
      (fun i ↦ hC _) (fun i ↦ hint i _)
  obtain ⟨Z,hZm,hZ0,hZi,hZmean,hZ⟩ := normalized_linear_envelope T hT
  refine ⟨Z,hZm,hZ0,hZi,?_,?_⟩
  · simpa only [Sym.card_sym_eq_choose, Fintype.card_fin] using hZmean
  · filter_upwards [hZ] with ω hω
    intro v
    have hpair (s : Ω) : |∑ t, monomial (ι := ι) v t * T t s| = ∏ i, |∑ j, v j * C j (Y i s)| := by
      rw [← symCoeff_identity, Finset.abs_prod]
    have he := hω (monomial (ι := ι) v)
    simp_rw [hpair] at he
    have hfact := hI.integral_fun_prod_comp (f := fun _ x ↦ |∑ j, v j * C j x|) hY
      (fun _ ↦ (continuous_abs.measurable.comp (Finset.measurable_fun_sum _
        (fun j _ ↦ measurable_const.mul (hC j)))).aestronglyMeasurable)
    rwa [hfact] at he

end LastIterate.Signs
