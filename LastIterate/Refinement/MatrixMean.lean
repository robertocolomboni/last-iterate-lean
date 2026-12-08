module
public import LastIterate.Refinement.GridEdges
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
/-! Second Cauchy–Schwarz on the actual, possibly random realized grids:
conditional Jensen is applied only *after* the Gram-prefix inequality. -/
public section
namespace LastIterate.Refinement
open Set Finset Real MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n d : ℕ} {G : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
omit [IsProbabilityMeasure P] in
theorem conditional_sqrt_charge {Z U : Ω → ℝ} (hU : Integrable U P)
    (hZ : AEStronglyMeasurable Z P) {m : MeasurableSpace Ω} {b L : ℝ} (hb : 0≤b) (hdom : ∀ w,Z w^2≤b*U w)
    (hcap : P[U | m]≤ᵐ[P] fun _ ↦ L) : P[Z | m]≤ᵐ[P] fun _ ↦ sqrt (b*L) := by
  let := mΩ
  have hi : Integrable (fun w ↦ Z w^2) P := (hU.const_mul b).mono' (hZ.pow 2) (.of_forall
    fun w ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hdom w)
  have hJ : (fun w ↦ (P[Z|m] w)^2)≤ᵐ[P] P[fun v ↦ Z v^2 | m] := by
    have hi' : Integrable (fun w ↦ ‖Z w‖^(2:ℝ)) P := by simpa [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hi
    simpa [Real.rpow_two,Real.norm_eq_abs,sq_abs] using (Integrable.norm_condExp_rpow_le (m:=m) (by norm_num : (1:ℝ)≤2) hi')
  have hc := condExp_mono (m:=m) hi (hU.smul b) (.of_forall hdom)
  filter_upwards [hJ,hc,condExp_smul (μ:=P) b U m,hcap] with w hh h1 h2 h3
  rw [h2,Pi.smul_apply,smul_eq_mul] at h1
  exact Real.le_sqrt_of_sq_le (hh.trans (h1.trans (mul_le_mul_of_nonneg_left h3 hb)))

namespace IntervalRecords
theorem children_measurable (J : IntervalRecords G n) (R N : ℕ) :
    MeasurableSet {w | N∈J.children R w} := by
  have e : {w | N∈J.children R w}=⋃ s,⋃ l,⋃ k,⋃ (_ : ∃ i,i<lastExponent l k R ∧ physicalLag l R i=N),{w | J.pick s w=some (l,k)} := by
    ext w; simp only [mem_ofPred_eq,J.mem_children,mem_iUnion]; aesop
  rw [e]; exact .iUnion fun s ↦ .iUnion fun l ↦ .iUnion fun k ↦ .iUnion fun _ ↦ G.le s _ (J.revealed s l k)

theorem children_sum_fixed (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (U : ℕ → Ω → ℝ) (w : Ω) :
    (∑ N∈J.children R w,U N w) = ∑ N∈Finset.Icc 1 n,({v | N∈J.children R v}).indicator (U N) w := by
  have he : (Finset.Icc 1 n).filter (fun N ↦ N∈J.children R w)=J.children R w := by
    ext N; rw [Finset.mem_filter,and_iff_right_iff_imp]; intro h
    obtain ⟨s,l,k,i,hp,hi,rfl⟩ := (J.mem_children R N w).mp h
    have hl := J.live_at hR hp (grid_mem_iff.mpr ⟨i,hi.le,rfl⟩)
    exact Finset.mem_Icc.mpr (((J.grids R hR).mem_live w _).mp hl).1
  rw [← he]; simp only [sum_filter,indicator_apply,mem_ofPred_eq]

omit [IsProbabilityMeasure P] in
theorem conditional_children_matrix (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (hd : 0<d)
    (hc : ∀ w s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l)
    (v y : ℕ → Ω → Euc d) (hv : ∀ N≤n,MemLp (v N) 2 P) (hy : ∀ N≤n,MemLp (y N) 2 P)
    (cap : ℕ) (hn : ∀ w,((J.grids R hR).live w).card≤cap)
    (m : MeasurableSpace Ω) (K : ℝ) : let := mΩ;
    let S := (J.grids R hR).live
    let U w := (∑ N∈S w,‖y N w‖^2)+rowPairs (S w) (fun M N ↦ |⟪v M w,y N w⟫|)
    (P[U | m]≤ᵐ[P] fun _ ↦ K) →
      P[fun w ↦ ∑ N∈J.children R w,|⟪truncate R (v (N*R^2) w),truncate R (y N w)⟫| | m]≤ᵐ[P]
        fun _ ↦ sqrt ((2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*K) := by
  intro _ S U hU
  let Z w := ∑ N∈J.children R w,|⟪truncate R (v (N*R^2) w),truncate R (y N w)⟫|
  have hZi : AEStronglyMeasurable Z P := by
    change AEStronglyMeasurable (fun w ↦ ∑ N∈J.children R w,_) P
    simp_rw [J.children_sum_fixed hR (fun N u ↦ |⟪truncate R (v (N*R^2) u),truncate R (y N u)⟫|)]
    simp only [← Finset.sum_apply]
    apply Finset.aestronglyMeasurable_sum; intro N hN
    by_cases hM : N*R^2≤n
    · apply AEStronglyMeasurable.indicator _ (J.children_measurable R N)
      exact (((trunc_measurable R).comp_aemeasurable (hv _ hM).aestronglyMeasurable.aemeasurable).aestronglyMeasurable.inner (𝕜:=ℝ)
        ((trunc_measurable R).comp_aemeasurable (hy N (Finset.mem_Icc.mp hN).2).aestronglyMeasurable.aemeasurable).aestronglyMeasurable).norm
    · have he : {w | N∈J.children R w}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr; intro w hh
        exact hM (((J.grids R hR).mem_live w _).mp (J.exact_neighbors hR w (hc w) hh).2.1).1.2
      simpa [he] using (aestronglyMeasurable_const (b:=(0:ℝ)) (μ:=P))
  have hUi : Integrable U P := ((J.grids R hR).live_integrable (fun N w ↦ ‖y N w‖^2) (fun N hN ↦
    (memLp_two_iff_integrable_sq_norm (hy N (Finset.mem_Icc.mp hN).2).aestronglyMeasurable).mp (hy N (Finset.mem_Icc.mp hN).2))).add
    ((J.grids R hR).live_pair_integrable _ (fun N hN M hM ↦ inner_abs_integrable (hv M (Finset.mem_Icc.mp hM).2) (hy N (Finset.mem_Icc.mp hN).2)))
  let C (T : ℕ) := 2*d*log (1+(T:ℝ)/d)
  have hC T : 0≤C T := by dsimp [C]; apply mul_nonneg (by positivity); exact log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg T (α:=ℝ)) (Nat.cast_nonneg d)])
  have hCM w : C (S w).card≤C cap := by
    dsimp [C]; gcongr; exact_mod_cast hn w
  apply conditional_sqrt_charge hUi hZi (mul_nonneg (hC _) (sq_nonneg _)) _ hU
  intro w
  have h0 : 0≤U w := by dsimp [U,rowPairs]; positivity
  have h := J.children_mass hR hd w (hc w) (fun N ↦ v N w) (fun N ↦ y N w)
  have hh := pow_le_pow_left₀ (by dsimp [Z]; positivity : 0≤Z w) h 2
  rw [mul_pow,Real.sq_sqrt (hC _),Real.sq_sqrt (mul_nonneg (sq_nonneg _) h0)] at hh
  exact hh.trans (by change C (S w).card*((R:ℝ)^2*U w)≤C cap*(R:ℝ)^2*U w
                     exact (mul_le_mul_of_nonneg_right (hCM w) (mul_nonneg (sq_nonneg _) h0)).trans_eq (mul_assoc _ _ _).symm)
end IntervalRecords
end LastIterate.Refinement
