module
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The norm-closed convex set of L² selections is weakly compact.
The Hilbert space here need not be finite dimensional; applying compactness
of a finite-dimensional Euclidean ball to this space would be invalid. -/
public section
namespace LastIterate.Panel
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

theorem hilbert_weak_bidual_surjective (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ V) := by
  intro b
  let R := InnerProductSpace.toDual ℝ V
  let b' := StrongDual.toWeakDual.symm b
  let f : StrongDual ℝ V := b'.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  let x := R.symm f
  refine ⟨toWeakSpace ℝ V x,?_⟩
  apply DFunLike.ext
  intro v
  change v x = b' v
  calc
    v x = ⟪R.symm v,x⟫ := (InnerProductSpace.toDual_symm_apply).symm
    _ = ⟪x,R.symm v⟫ := real_inner_comm _ _
    _ = f (R.symm v) := InnerProductSpace.toDual_symm_apply
    _ = b' v := by change b' (R (R.symm v)) = _; rw [R.apply_symm_apply]

theorem weak_compact_hilbert_convex {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {S : Set V} (hc : Convex ℝ S) (hs : IsClosed S) (hb : Bornology.IsBounded S) :
    IsCompact (toWeakSpace ℝ V '' S) := by
  have h := NormedSpace.isCompact_closure_of_isBounded (𝕜 := ℝ) (X := V) (toWeakSpace ℝ V '' S)
    (by rwa [Set.preimage_image_eq _ (toWeakSpace ℝ V).injective])
    (by rw [(hilbert_weak_bidual_surjective V).range_eq]; exact subset_univ _)
  rwa [← hc.toWeakSpace_closure (𝕜 := ℝ),hs.closure_eq] at h

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

@[expose] def L2Selections (μ : Measure Ω) (F : Ω → Set E) : Set (Lp E 2 μ) :=
  {u | ∀ᵐ x ∂μ, u x ∈ F x}

omit [IsProbabilityMeasure μ] [CompleteSpace E] in
theorem selectionSet_convex (F : Ω → Set E) (hf : ∀ x, Convex ℝ (F x)) :
    Convex ℝ (L2Selections μ F) := by
  intro f hf' g hg' a b ha hb hab
  have hadd := Lp.coeFn_add (a • f) (b • g)
  have h1 := Lp.coeFn_smul a f
  have h2 := Lp.coeFn_smul b g
  filter_upwards [hf',hg',hadd,h1,h2] with x hx hy he he₁ he₂
  rw [he]
  change (a • f) x + (b • g) x ∈ F x
  rw [he₁,he₂]
  exact hf x hx hy ha hb hab

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem selectionSet_closed (F : Ω → Set E) (hc : ∀ x, IsClosed (F x)) :
    IsClosed (L2Selections μ F) := by
  apply IsSeqClosed.isClosed
  intro u g hu hg
  obtain ⟨s,_,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hmem : ∀ᵐ x ∂μ, ∀ n, u (s n) x ∈ F x := ae_all_iff.mpr (fun n ↦ hu (s n))
  filter_upwards [hmem,hlim] with x hx hL
  exact (hc x).mem_of_tendsto hL (.of_forall hx)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem selectionSet_bounded (F : Ω → Set E) (hb : ∀ x, ∀ y ∈ F x, ‖y‖ ≤ 1) :
    Bornology.IsBounded (L2Selections μ F) := by
  apply (Metric.isBounded_closedBall (x := (0:Lp E 2 μ)) (r := 1)).subset
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  have hh := Lp.norm_le_of_ae_bound (f := u) (C := 1) zero_le_one
    (Filter.Eventually.mono hu (fun x hx ↦ hb x (u x) hx))
  simpa [measureUnivNNReal] using hh

theorem weak_compact_selections (F : Ω → Set E) (hf : ∀ x, Convex ℝ (F x))
    (hc : ∀ x, IsClosed (F x)) (hb : ∀ x, ∀ y ∈ F x, ‖y‖ ≤ 1) :
    IsCompact (toWeakSpace ℝ (Lp E 2 μ) '' L2Selections μ F) :=
  weak_compact_hilbert_convex (selectionSet_convex F hf) (selectionSet_closed F hc) (selectionSet_bounded F hb)

/-- Integration as a bounded linear map on the *original* L² class.
The operator norm bound follows from L¹ <= L² on a probability space. -/
@[expose] noncomputable def L2Mean (μ : Measure Ω) [IsProbabilityMeasure μ] : Lp E 2 μ →L[ℝ] E := by
  let m : Lp E 2 μ →ₗ[ℝ] E := {
    toFun := fun u ↦ ∫ x, u x ∂μ
    map_add' := fun u v ↦ (integral_congr_ae (Lp.coeFn_add u v)).trans
      (integral_add ((Lp.memLp u).integrable (by norm_num)) ((Lp.memLp v).integrable (by norm_num)))
    map_smul' := fun c u ↦ (integral_congr_ae (Lp.coeFn_smul c u)).trans (integral_smul c _) }
  apply m.mkContinuous 1
  intro u
  rw [one_mul,Lp.norm_def]
  change ‖∫ x, u x ∂μ‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
  exact ENNReal.toReal_mono (Lp.memLp u).ne
    ((lintegral_eNorm_le_eLpNorm_one (f := fun x ↦ u x)).trans
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ENNReal) ≤ 2)))

omit [CompleteSpace E] in
theorem L2Mean_apply (u : Lp E 2 μ) : L2Mean μ u = ∫ x, u x ∂μ := rfl

/-- Weak compactness passes to the *actual set of integrals*, not just
its closure. The output space is finite dimensional; the input L² space
can be infinite dimensional and does not have its norm topology here. -/
theorem compact_means [FiniteDimensional ℝ E] (F : Ω → Set E) (hf : ∀ x, Convex ℝ (F x))
    (hc : ∀ x, IsClosed (F x)) (hb : ∀ x, ∀ y ∈ F x, ‖y‖ ≤ 1) :
    IsCompact ((L2Mean μ) '' L2Selections μ F) := by
  let _ : FiniteDimensional ℝ (WeakSpace ℝ E) := LinearEquiv.finiteDimensional (toWeakSpace ℝ E)
  have hback : Continuous (toWeakSpace ℝ E).symm :=
    (toWeakSpace ℝ E).symm.toLinearMap.continuous_of_finiteDimensional
  have h := (weak_compact_selections (μ := μ) F hf hc hb).image
    (hback.comp (WeakSpace.map (L2Mean (E:=E) μ)).continuous)
  convert h using 1
  rw [Set.image_image]
  rfl

end LastIterate.Panel
