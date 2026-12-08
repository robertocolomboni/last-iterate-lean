module

public import LastIterate.Signs.SymmetricProducts
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Products of normalized projections (`sign:products`) -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q r : ℕ}

/-- The row's denominator A_i(v) in the manuscript. -/
@[expose] noncomputable def projectionMass (P : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin q)) (v : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∫ ω, |⟪v,Y ω⟫| ∂P

/-- The ratio is used only in directions of positive mass. -/
@[expose] noncomputable def projectionRatio (P : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin q)) (v : EuclideanSpace ℝ (Fin q)) (ω : Ω) : ℝ :=
  |⟪v,Y ω⟫| / projectionMass P Y v

private lemma coord_inner (v y : EuclideanSpace ℝ (Fin q)) :
    ∑ j, v j * y j = ⟪v,y⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem subset_product_envelope {Y : Fin r → Ω → EuclideanSpace ℝ (Fin q)}
    (hI : iIndepFun Y P) (hi : ∀ i, Integrable (Y i) P) (I : Finset (Fin r)) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧ Integrable Z P ∧
      (∫ ω, Z ω ∂P) ≤ (q + I.card - 1).choose I.card ∧
      ∀ᵐ ω ∂P, ∀ v, (∀ i, 0 < projectionMass P (Y i) v) →
          (∏ i ∈ I, projectionRatio P (Y i) v ω) ≤ Z ω := by
  let C (j : Fin q) := EuclideanSpace.proj (𝕜 := ℝ) j
  have hind : iIndepFun (fun i : I ↦ Y i.val) P :=
    iIndepFun.precomp (Subtype.val_injective (p := fun i ↦ i ∈ I)) hI
  obtain ⟨Z, hm, h0, hiZ, hmean, hZ⟩ :=
    symmetric_product_envelope (Y := fun i : I ↦ Y i.val) hind
      (fun (i : I) ↦ (hi i).aemeasurable) (fun j ↦ C j) (fun j ↦ (C j).continuous.measurable)
      (fun i j ↦ (C j).integrable_comp (hi i))
  refine ⟨Z, hm, h0, hiZ, by simpa using hmean, ?_⟩
  filter_upwards [hZ] with ω hω
  intro v hv
  have h := hω (fun j ↦ v j)
  have hc (i : I) (s : Ω) : ∑ j, v j * C j (Y i s) = ⟪v,Y i s⟫ := coord_inner _ _
  simp_rw [hc] at h
  rw [Finset.prod_coe_sort (f := fun i ↦ |⟪v,Y i ω⟫|),
    Finset.prod_coe_sort (f := fun i ↦ ∫ s, |⟪v,Y i s⟫| ∂P)] at h
  simp only [projectionRatio, Finset.prod_div_distrib]
  apply (div_le_iff₀ (Finset.prod_pos (fun i _ ↦ hv i))).mpr
  exact h.trans_eq (mul_comm ..)

/-- A measurable majorant for the uniform product, before Markov's inequality.
The exact intermediate expectation bound in the manuscript is retained. -/
theorem projection_product_majorant {Y : Fin r → Ω → EuclideanSpace ℝ (Fin q)}
    (hI : iIndepFun Y P) (hi : ∀ i, Integrable (Y i) P) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧ Integrable Z P ∧
      (∫ ω, Z ω ∂P) ≤ (2 : ℝ)^r * (q+r).choose r ∧
      ∀ᵐ ω ∂P, ∀ v, (∀ i, 0 < projectionMass P (Y i) v) →
        (∏ i, max 1 (projectionRatio P (Y i) v ω)) ≤ Z ω := by
  classical
  choose W hm h0 hInt hmean hW using subset_product_envelope hI hi
  let Z (ω : Ω) := ∑ I, W I ω
  refine ⟨Z, Finset.measurable_fun_sum _ (fun I _ ↦ hm I),
    (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ h0 _ _)),
    integrable_finsetSum _ (fun I _ ↦ hInt I), ?_, ?_⟩
  · change (∫ ω, ∑ I, W I ω ∂P) ≤ _
    rw [integral_finsetSum _ (fun I _ ↦ hInt I)]
    have hbin (I : Finset (Fin r)) : (q+I.card-1).choose I.card ≤ (q+r).choose r := by
      have hcard : I.card ≤ r := by simpa using I.card_le_univ
      calc
        _ ≤ (q+I.card).choose I.card := Nat.choose_le_choose _ (by omega)
        _ = (q+I.card).choose q := Nat.choose_symm_add.symm
        _ ≤ (q+r).choose q := Nat.choose_le_choose _ (by omega)
        _ = _ := Nat.choose_symm_add
    calc
      _ ≤ ∑ _I : Finset (Fin r), ((q+r).choose r : ℝ) :=
        Finset.sum_le_sum (fun I _ ↦ (hmean I).trans (Nat.cast_le.mpr (hbin I)))
      _ = _ := by simp [Fintype.card_finset]
  · filter_upwards [ae_all_iff.mpr hW] with ω hω
    intro v hv
    let L (i : Fin r) := projectionRatio P (Y i) v ω
    have hn (i) : 0 ≤ L i := div_nonneg (abs_nonneg _) (hv i).le
    calc
      _ ≤ ∏ i, (L i + 1) := Finset.prod_le_prod₀ (fun _ _ ↦ le_max_of_le_left zero_le_one)
        (fun i _ ↦ max_le (by linarith only [hn i]) (by linarith only [hn i]))
      _ = ∑ I : Finset (Fin r), ∏ i ∈ I, L i := by
        simp [Fintype.prod_add]
      _ ≤ Z ω := Finset.sum_le_sum (fun I _ ↦ hω I v hv)

/-- Manuscript `sign:products`. A single measurable exceptional set of
probability at most exp(−r) works simultaneously for every allowed direction.
The independent integrable vectors may have distinct laws. -/
theorem sign_products {Y : Fin r → Ω → EuclideanSpace ℝ (Fin q)}
    (hI : iIndepFun Y P) (hi : ∀ i, Integrable (Y i) P) (hqr : q ≤ r) :
    ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ Real.exp (-(r : ℝ)) ∧
      ∀ ω ∉ B, ∀ v, (∀ i, 0 < projectionMass P (Y i) v) →
        ∑ i, Real.log (max 1 (projectionRatio P (Y i) v ω)) ≤ (1+3*Real.log 2)*r := by
  classical
  obtain ⟨Z,hm,h0,hiZ,hmean,hZ⟩ := projection_product_majorant hI hi
  have hb : (∫ ω, Z ω ∂P) ≤ (2 : ℝ)^(3*r) := by
    refine hmean.trans ?_
    have hc : ((q+r).choose r : ℝ) ≤ (2 : ℝ)^(q+r) := by exact_mod_cast Nat.choose_le_two_pow (q+r) r
    calc
      _ ≤ (2 : ℝ)^r * 2^(q+r) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (2 : ℝ)^(r+(q+r)) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  let t := Real.exp r * (2 : ℝ)^(3*r)
  have ht : 0 < t := by dsimp [t]; positivity
  let A := {ω | t ≤ Z ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hm
  have hmark := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall h0) hiZ t).trans hb
  have hPA : P.real A ≤ Real.exp (-(r : ℝ)) := by
    apply (mul_le_mul_iff_right₀ ht).mp
    change t * P.real A ≤ t * Real.exp (-(r : ℝ))
    rw [show t * Real.exp (-(r : ℝ)) = (2 : ℝ)^(3*r) by
      dsimp [t]
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]]
    exact hmark
  obtain ⟨N,hsub,hN,hPN⟩ := exists_measurable_superset_of_null (ae_iff.mp hZ)
  refine ⟨N ∪ A,hN.union hA,?_,?_⟩
  · exact (measureReal_union_le N A).trans (by simpa [measureReal_def, hPN] using hPA)
  · intro ω hw v hv
    have hwN : ω ∉ N := fun h ↦ hw (Or.inl h)
    have hwA : ¬ t ≤ Z ω := fun h ↦ hw (Or.inr h)
    have hg : ∀ v, (∀ i, 0 < projectionMass P (Y i) v) →
        (∏ i, max 1 (projectionRatio P (Y i) v ω)) ≤ Z ω := by
      by_contra hh
      exact hwN (hsub hh)
    let L (i : Fin r) := max 1 (projectionRatio P (Y i) v ω)
    have hL (i) : 0 < L i := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    calc
      ∑ i, Real.log (L i) = Real.log (∏ i, L i) :=
        (Real.log_prod (fun i _ ↦ (hL i).ne')).symm
      _ ≤ Real.log t := Real.log_le_log (Finset.prod_pos (fun i _ ↦ hL i)) ((hg v hv).trans (le_of_not_ge hwA))
      _ = _ := by
        dsimp [t]
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
        push_cast
        ring

end LastIterate.Signs
