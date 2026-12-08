module

public import LastIterate.Signs.Blocks
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Growth of the first absolute moment of i.i.d. partial sums

We use h=floor(n/m) independent blocks of m contiguous increments.
The underlying product law is regrouped explicitly; no assumptions about
block sums being independent or identically distributed are introduced.
-/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

noncomputable abbrev rows (ν : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n ↦ ν)

private theorem preserves_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} {T : A → B} (h : MeasurePreserving T P Q)
    {f : B → ℝ} (hf : Measurable f) : (∫ a, f (T a) ∂P) = ∫ b, f b ∂Q := by
  rw [← h.map_eq, integral_map h.aemeasurable hf.aestronglyMeasurable]

theorem sum_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (n : ℕ) : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i) (rows ν n) := by
  apply integrable_finsetSum
  exact fun i _ ↦ (measurePreserving_eval (fun _ : Fin n ↦ ν) i).integrable_comp_of_integrable hi

theorem sum_centered {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) (m : ℕ) : (∫ u : Fin m → ℝ, ∑ j, u j ∂rows ν m) = 0 := by
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    exact (preserves_integral (measurePreserving_eval (fun _ : Fin m ↦ ν) i) measurable_id).trans hc
  · exact fun i _ ↦ (measurePreserving_eval (fun _ : Fin m ↦ ν) i).integrable_comp_of_integrable hi

/-- Conditional Jensen with the final fresh centered increment, evaluated as
an iterated integral under its actual independent product law. -/
theorem blockAbs_monotone (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) : Monotone (blockAbs ν) := by
  apply monotone_nat_of_le_succ
  intro n
  let f (u : ℝ × (Fin n → ℝ)) := |u.1 + ∑ i, u.2 i|
  have hscalar : Integrable (fun u : ℝ × (Fin n → ℝ) ↦ u.1) (ν.prod (rows ν n)) :=
    measurePreserving_fst.integrable_comp_of_integrable hi
  have hrest : Integrable (fun u : ℝ × (Fin n → ℝ) ↦ ∑ i, u.2 i) (ν.prod (rows ν n)) :=
    measurePreserving_snd.integrable_comp_of_integrable (sum_integrable hi n)
  have hf : Integrable f (ν.prod (rows ν n)) := (hscalar.add hrest).abs
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ν) 0).integral_comp' f
  have hval : blockAbs ν (n+1) = ∫ u, f u ∂ν.prod (rows ν n) := by
    refine (integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ ?_))).trans he
    change |∑ i, x i| = |x 0 + ∑ i, x ((0 : Fin (n+1)).succAbove i)|
    rw [(0 : Fin (n+1)).sum_univ_succAbove]
  rw [hval, integral_prod_symm _ hf]
  apply integral_mono (sum_integrable hi n).abs hf.integral_prod_right
  intro x
  have hj := norm_integral_le_integral_norm (μ := ν) (fun t : ℝ ↦ t + ∑ i, x i)
  have hi' : Integrable (fun t : ℝ ↦ t) ν := hi
  rw [integral_add hi' (integrable_const _), hc, zero_add] at hj
  simpa [f, Real.norm_eq_abs] using hj

private def flatten {h m : ℕ} (u : Fin h → Fin m → ℝ) (i : Fin (h*m)) : ℝ :=
  u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Flattening a matrix of independent row-vectors of independent coordinates
gives exactly the original scalar product law in contiguous block order. -/
private theorem flatten_preserves (ν : Measure ℝ) [IsProbabilityMeasure ν] (h m : ℕ) :
    MeasurePreserving (flatten (h := h) (m := m)) (Measure.pi (fun _ : Fin h ↦ rows ν m))
      (rows ν (h*m)) := by
  have hm : Measurable (flatten (h := h) (m := m)) := by
    apply measurable_pi_iff.mpr
    intro i
    dsimp [flatten]
    fun_prop
  refine ⟨hm, (Measure.pi_eq (fun s hs ↦ ?_)).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  have he : flatten ⁻¹' (univ.pi s) = univ.pi
      (fun i : Fin h ↦ univ.pi (fun j : Fin m ↦ s (finProdFinEquiv (i,j)))) := by
    ext u
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hu i j
      simpa [flatten] using hu (finProdFinEquiv (i,j))
    · intro hu i
      obtain ⟨⟨a,b⟩, rfl⟩ := finProdFinEquiv.surjective i
      simpa [flatten] using hu a b
  rw [he, Measure.pi_pi]
  simp only [rows, Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact finProdFinEquiv.prod_comp (fun i ↦ ν (s i))

private theorem flatten_sum {h m : ℕ} (u : Fin h → Fin m → ℝ) :
    (∑ i, flatten u i) = ∑ i, ∑ j, u i j := by
  rw [← finProdFinEquiv.sum_comp (flatten u)]
  simp only [flatten, Equiv.symm_apply_apply]
  exact Fintype.sum_prod_type' _

/-- The block comparison after identifying B with the sum of m independent
originals and the sum of h such blocks with the sum of h*m originals. -/
theorem growth_at_multiple (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) (m : ℕ) {h : ℕ} (hh : 0 < h) :
    Real.sqrt h * blockAbs ν m ≤ 4 * blockAbs ν (h*m) := by
  let s (u : Fin m → ℝ) := ∑ j, u j
  have hms : Measurable s := by dsimp [s]; fun_prop
  let β := (rows ν m).map s
  let _ : IsProbabilityMeasure β := Measure.isProbabilityMeasure_map_iff hms.aemeasurable |>.mpr inferInstance
  have hLaw : MeasurePreserving s (rows ν m) β := ⟨hms, rfl⟩
  have hib : Integrable id β :=
    (hLaw.integrable_comp aestronglyMeasurable_id).mp (sum_integrable hi m)
  have hcb : (∫ t : ℝ, t ∂β) = 0 := by
    have he := preserves_integral hLaw measurable_id
    change (∫ u, s u ∂rows ν m) = ∫ t : ℝ, t ∂β at he
    rw [← he]
    exact sum_centered hi hc m
  have hleft : (∫ t : ℝ, |t| ∂β) = blockAbs ν m :=
    (preserves_integral hLaw (f := fun t : ℝ ↦ |t|) (by fun_prop)).symm
  have hright : blockAbs β h = blockAbs ν (h*m) := by
    let A (v : Fin h → ℝ) := |∑ i, v i|
    let C (v : Fin (h*m) → ℝ) := |∑ i, v i|
    have ha : Measurable A := by dsimp [A]; fun_prop
    have hb : Measurable C := by dsimp [C]; fun_prop
    have hrows := measurePreserving_pi _ _ (fun _ : Fin h ↦ hLaw)
    have he₁ := preserves_integral hrows ha
    have he₂ := preserves_integral (flatten_preserves ν h m) hb
    exact he₁.symm.trans ((integral_congr_ae (Filter.Eventually.of_forall
      (fun u ↦ congrArg abs (flatten_sum u).symm))).trans he₂)
  simpa only [hleft, hright] using centered_block_growth β hib hcb hh

/-- `sign:growth` for the scalar projected law, with numerical K=8. -/
theorem sign_growth (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    blockAbs ν m ≤ 8 * Real.sqrt ((m : ℝ) / n) * blockAbs ν n := by
  let h := n / m
  have hh : 0 < h := Nat.div_pos hmn hm
  have hle : h*m ≤ n := Nat.div_mul_le_self n m
  have h1 := growth_at_multiple ν hi hc m hh
  have h2 := blockAbs_monotone ν hi hc hle
  have hr : n ≤ m * (2*h) := (Nat.lt_mul_div_succ n hm).le.trans
    (Nat.mul_le_mul_left m (show n/m+1 ≤ 2*h by change h+1 ≤ 2*h; omega))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (hm.trans_le hmn)
  have hr' : (n : ℝ) ≤ (m : ℝ) * (2 * h) := by exact_mod_cast hr
  let a := Real.sqrt ((m : ℝ) / n)
  let b := Real.sqrt (h : ℝ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = (m : ℝ) / n := Real.sq_sqrt (by positivity)
  have hb2 : b^2 = h := Real.sq_sqrt (by positivity)
  have hratio : 1 ≤ 2 * a * b := by
    have he : (2*a*b)^2 = 4 * ((m : ℝ) / n) * h := by rw [mul_pow, mul_pow, ha2, hb2]; ring
    have hl : (1 : ℝ) ≤ 4 * ((m : ℝ) / n) * h := by
      field_simp
      nlinarith only [hr', mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) (Nat.cast_nonneg h)]
    nlinarith only [he, hl, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) hb]
  have hnonneg : 0 ≤ blockAbs ν m := integral_nonneg (fun _ ↦ abs_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hratio hnonneg
  have hscale := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha)
  change (2 * a) * (b * blockAbs ν m) ≤ _ at hscale
  change blockAbs ν m ≤ 8 * a * blockAbs ν n
  linarith only [hmul, hscale]

/-- A finite i.i.d. tuple on an arbitrary probability space has the moment
computed using the canonical finite product, with no infinite extension. -/
theorem iid_abs_sum_fin_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hiid : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P) :
    (∫ ω, |∑ i, X i ω| ∂P) = blockAbs ν n := by
  have hf := hiid.hasLaw_pi hlaw
  exact hf.integral_comp (f := fun u : Fin n → ℝ ↦ |∑ i, u i|) (by fun_prop)

/-- Finite-supply version of equation `sign:growth`: only the n given
observations are required. The left sum uses their first m coordinates. -/
theorem sign_growth_projection_fin {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {m n : ℕ} {X : Fin n → Ω → E} (hiid : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hi : Integrable id μ) (hc : (∫ x : E, x ∂μ) = 0) (v : E)
    (hm : 0 < m) (hmn : m ≤ n) :
    (∫ ω, |⟪v, ∑ i : Fin m, X (i.castLE hmn) ω⟫| ∂P) ≤
      8 * Real.sqrt ((m : ℝ) / n) * (∫ ω, |⟪v, ∑ i, X i ω⟫| ∂P) := by
  let L := innerSL ℝ v
  let ν := μ.map L
  have hL : MeasurePreserving L μ ν := ⟨L.continuous.measurable, rfl⟩
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hi' : Integrable id ν := (hL.integrable_comp aestronglyMeasurable_id).mp (L.integrable_comp hi)
  have hc' : (∫ t : ℝ, t ∂ν) = 0 := by
    have he := preserves_integral hL measurable_id
    change (∫ x, L x ∂μ) = ∫ t : ℝ, t ∂ν at he
    rw [← he]
    have hcomm := L.integral_comp_comm hi
    simpa only [id_eq, hc, map_zero] using hcomm
  have hind := hiid.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)
  have hmom {j : ℕ} (e : Fin j → Fin n) (he : Function.Injective e) :
      (∫ ω, |⟪v, ∑ i, X (e i) ω⟫| ∂P) = blockAbs ν j := by
    have hd := iid_abs_sum_fin_eq (hind.precomp he) (fun i ↦ hL.comp_hasLaw (hlaw (e i)))
    simpa only [inner_sum, Function.comp_apply, L, innerSL_apply_apply] using hd
  have he : Function.Injective (Fin.castLE hmn) :=
    fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin n ↦ i.val) h)
  have hmfull : (∫ ω, |⟪v, ∑ i, X i ω⟫| ∂P) = blockAbs ν n := hmom id Function.injective_id
  rw [hmom _ he, hmfull]
  exact sign_growth ν hi' hc' hm hmn

/-- Original sequence formulation; it is just the finite-supply version
applied to the first n observations. -/
theorem sign_growth_projection {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hiid : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hi : Integrable id μ) (hc : (∫ x : E, x ∂μ) = 0) (v : E)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (∫ ω, |⟪v, ∑ i : Fin m, X i.val ω⟫| ∂P) ≤
      8 * Real.sqrt ((m : ℝ) / n) * (∫ ω, |⟪v, ∑ i : Fin n, X i.val ω⟫| ∂P) := by
  exact sign_growth_projection_fin (X := fun i : Fin n ↦ X i.val) (hiid.precomp (Fin.val_injective (n := n)))
    (fun i : Fin n ↦ hlaw i.val) hi hc v hm hmn

end LastIterate.Signs
