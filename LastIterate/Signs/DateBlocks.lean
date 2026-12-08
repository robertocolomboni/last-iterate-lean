module

public import LastIterate.Signs.Growth
public import LastIterate.Signs.Rows
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Disjoint blocks of the actual observations, and their projections -/
public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

/-- Currying the coordinates of a finite product measure groups them into
independent rows of possibly distinct lengths. -/
theorem product_blocks_curry {ι E : Type*} [Fintype ι] [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (s : ι → ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry (fun i (_ : Fin (s i)) ↦ E))
      (Measure.pi (fun _ : Σ i, Fin (s i) ↦ μ))
      (Measure.pi (fun i ↦ Measure.pi (fun _ : Fin (s i) ↦ μ))) := by
  let e := MeasurableEquiv.piCurry (fun i (_ : Fin (s i)) ↦ E)
  suffices h : MeasurePreserving e.symm (Measure.pi (fun i ↦ Measure.pi (fun _ : Fin (s i) ↦ μ)))
      (Measure.pi (fun _ : Σ i, Fin (s i) ↦ μ)) from h.symm
  refine ⟨e.symm.measurable, (Measure.pi_eq (fun t ht ↦ ?_)).symm⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht)]
  have hrect : e.symm ⁻¹' (Set.univ.pi t) = Set.univ.pi (fun i ↦ Set.univ.pi (fun j ↦ t ⟨i,j⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · exact fun h i j ↦ h ⟨i,j⟩
    · rintro h ⟨i,j⟩
      exact h i j
  rw [hrect, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun z : Σ i, Fin (s i) ↦ μ (t z))).symm

/-- Reindexing a finite i.i.d. supply by any injective family of indices
gives independent rows, without extending the observations beyond that supply. -/
theorem iid_grouped_rows {ι α E Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]
    {X : α → Ω → E} (hI : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (s : ι → ℕ) (f : (i : ι) → Fin (s i) → α) (hf : Function.Injective (Sigma.uncurry f)) :
    iIndepFun (fun i ω j ↦ X (f i j) ω) P := by
  have hm (i : ι) : HasLaw (fun ω j ↦ X (f i j) ω) (Measure.pi (fun _ : Fin (s i) ↦ μ)) P :=
    (hI.precomp (show Function.Injective (f i) from fun j j' h ↦ by
      have hh := hf (show Sigma.uncurry f ⟨i,j⟩ = Sigma.uncurry f ⟨i,j'⟩ from h)
      simpa using hh)).hasLaw_pi (fun j ↦ hlaw _)
  apply (iIndepFun_iff_hasLaw_pi_pi hm).mpr
  have hflat := (hI.precomp hf).hasLaw_pi (fun z ↦ hlaw (Sigma.uncurry f z))
  exact (product_blocks_curry μ s).comp_hasLaw hflat

variable {E Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [IsProbabilityMeasure μ]

/-- Absolute moment of a sum of n independent scalar projections of the
common law; measured on the canonical finite product, at every date. -/
@[expose] noncomputable def projectedMoment (μ : Measure E) (v : E) (n : ℕ) : ℝ :=
  blockAbs (μ.map (innerSL ℝ v)) n

private theorem projected_law_data (hi : Integrable id μ) (hc : (∫ x : E, x ∂μ)=0) (v : E) :
    let ν := μ.map (innerSL ℝ v)
    IsProbabilityMeasure ν ∧ Integrable id ν ∧ (∫ t : ℝ, t ∂ν)=0 := by
  let L := innerSL ℝ v
  have h : MeasurePreserving L μ (μ.map L) := ⟨L.continuous.measurable,rfl⟩
  refine ⟨(Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance,
    (h.integrable_comp aestronglyMeasurable_id).mp (L.integrable_comp hi),?_⟩
  rw [← h.hasLaw.integral_eq]
  simpa only [id_eq,hc,map_zero] using L.integral_comp_comm hi

omit [CompleteSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem projectedMoment_nonneg (v : E) (n : ℕ) : 0 ≤ projectedMoment μ v n :=
  integral_nonneg (fun _ ↦ abs_nonneg _)

theorem projectedMoment_mono (hi : Integrable id μ) (hc : (∫ x : E, x ∂μ)=0) (v : E) :
    Monotone (projectedMoment μ v) := by
  obtain ⟨hP,hI,hC⟩ := projected_law_data hi hc v
  exact blockAbs_monotone _ hI hC

theorem projectedMoment_growth (hi : Integrable id μ) (hc : (∫ x : E, x ∂μ)=0)
    (v : E) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    projectedMoment μ v m ≤ 8 * Real.sqrt ((m:ℝ)/n) * projectedMoment μ v n := by
  obtain ⟨hP,hI,hC⟩ := projected_law_data hi hc v
  exact sign_growth _ hI hC hm hmn

omit [CompleteSpace E] in
theorem projectedMoment_eq_of_iid {n : ℕ} {Y : Fin n → Ω → E} (hI : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) μ P) (v : E) :
    (∫ ω, |⟪v,∑ j, Y j ω⟫| ∂P) = projectedMoment μ v n := by
  let L := innerSL ℝ v
  have hL : MeasurePreserving L μ (μ.map L) := ⟨L.continuous.measurable,rfl⟩
  let _ : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have h := iid_abs_sum_fin_eq (hI.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable))
    (fun i ↦ hL.comp_hasLaw (hY i))
  simpa only [projectedMoment, inner_sum, Function.comp_apply, L, innerSL_apply_apply] using h

omit [CompleteSpace E] in
/-- Split the original sum into its two disjoint blocks and apply the
ordinary triangle inequality in L¹. -/
theorem projectedMoment_subadd (hi : Integrable id μ) (v : E) (a b : ℕ) :
    projectedMoment μ v (a+b) ≤ projectedMoment μ v a + projectedMoment μ v b := by
  let P := Measure.pi (fun _ : Fin (a+b) ↦ μ)
  let X (i : Fin (a+b)) (x : Fin (a+b) → E) := x i
  have hI : iIndepFun X P := iIndepFun_pi (μ := fun _ : Fin (a+b) ↦ μ)
    (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hl (i) : HasLaw (X i) μ P := (measurePreserving_eval (fun _ : Fin (a+b) ↦ μ) i).hasLaw
  have he₁ : Function.Injective (Fin.castAdd b : Fin a → Fin (a+b)) := Fin.castAdd_injective ..
  have he₂ : Function.Injective (Fin.natAdd a : Fin b → Fin (a+b)) := Fin.natAdd_injective ..
  let U (x : Fin (a+b) → E) := ∑ i : Fin a, x (Fin.castAdd b i)
  let V (x : Fin (a+b) → E) := ∑ i : Fin b, x (Fin.natAdd a i)
  have hU := projectedMoment_eq_of_iid (Y := fun i : Fin a ↦ X (Fin.castAdd b i))
    (hI.precomp he₁) (fun i ↦ hl _) v
  have hV := projectedMoment_eq_of_iid (Y := fun i : Fin b ↦ X (Fin.natAdd a i))
    (hI.precomp he₂) (fun i ↦ hl _) v
  have hUV := projectedMoment_eq_of_iid hI hl v
  rw [← hUV, ← hU, ← hV]
  have hUi : Integrable U P := integrable_finsetSum _ (fun i _ ↦ (hl (Fin.castAdd b i)).integrable hi)
  have hVi : Integrable V P := integrable_finsetSum _ (fun i _ ↦ (hl (Fin.natAdd a i)).integrable hi)
  have h₁ : Integrable (fun x ↦ |⟪v,U x⟫|) P := ((innerSL ℝ v).integrable_comp hUi).abs
  have h₂ : Integrable (fun x ↦ |⟪v,V x⟫|) P := ((innerSL ℝ v).integrable_comp hVi).abs
  change (∫ x, |⟪v,∑ i, x i⟫| ∂P) ≤ (∫ x, |⟪v,U x⟫| ∂P) + ∫ x, |⟪v,V x⟫| ∂P
  rw [← integral_add h₁ h₂]
  have hsum (x : Fin (a+b) → E) : (∑ i, x i) = U x + V x := Fin.sum_univ_add ..
  simp_rw [hsum,inner_add_right]
  have h₃ : Integrable (fun x ↦ |⟪v,U x⟫+⟪v,V x⟫|) P :=
    (((innerSL ℝ v).integrable_comp hUi).add ((innerSL ℝ v).integrable_comp hVi)).abs
  exact integral_mono h₃ (h₁.add h₂) (fun x ↦ abs_add_le ..)

omit [CompleteSpace E] in
/-- A single projection on the unsummed law. -/
theorem projectedMoment_one (v : E) : projectedMoment μ v 1 = ∫ x, |⟪v,x⟫| ∂μ := by
  have hI : iIndepFun (fun _ : Fin 1 ↦ (id : E → E)) μ :=
    iIndepFun.of_subsingleton
  have h := projectedMoment_eq_of_iid hI (fun _ ↦ MeasurePreserving.id μ |>.hasLaw) v
  simpa using h.symm

omit [CompleteSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
@[simp] theorem projectedMoment_zero (v : E) : projectedMoment μ v 0 = 0 := by
  simp [projectedMoment, blockAbs]

end LastIterate.Signs
