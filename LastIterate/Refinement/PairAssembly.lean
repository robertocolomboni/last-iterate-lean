module
public import LastIterate.Refinement.SignedPairs
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Finset Real Set MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n d : ℕ} {G : Filtration ℕ mΩ}
variable {P : Measure Ω} [IsProbabilityMeasure P]
namespace GridRecords
omit [IsProbabilityMeasure P] in
theorem live_pair_integrable (J : GridRecords G n) (F : ℕ → ℕ → Ω → ℝ)
    (hF : ∀ N∈Finset.Icc 1 n,∀ M∈Finset.Icc 1 n,Integrable (F M N) P) :
    Integrable (fun w ↦ rowPairs (J.live w) (fun M N ↦ F M N w)) P := by
  apply J.live_integrable
  intro N hN
  simp_rw [sum_filter]
  apply J.live_integrable
  intro M hM; by_cases hh : N<M <;> simp [hh,hF N hN M hM]

@[expose] noncomputable def supportCost (X : ℕ → Ω → Euc d) (n N : ℕ) (C E : ℕ → Ω → ℝ) (w : Ω) : ℝ :=
  ‖lagVector X n N w‖^2/2+6*(C N w+E N w)

omit [IsProbabilityMeasure P] in
theorem residual_abs_le_signed (J : GridRecords G n) (X : ℕ → Ω → Euc d) (w : Ω)
    (hsep : separated (J.live w)) (f : Euc d → ℝ) (ω h C E : ℕ → Ω → ℝ)
    (hω : ∀ i ∈ J.live w, 0 < ω i w ∧ ω i w ≤ i)
    (hC : ∀ i ∈ J.live w, 0 ≤ C i w) (hE : ∀ i ∈ J.live w, 0 ≤ E i w)
    (hh : ∀ M∈J.live w,∀ N∈J.live w,N<M → h M w≤h N w)
    (hu : ∀ M∈J.live w,f (meanStart X n M w)≤h M w+C M w)
    (hl : ∀ M∈J.live w,∀ N∈J.live w,N<M →
      h N w+⟪(sqrt N/ω N w) • lagResidual G P X n N w,meanStart X n M w-X n w⟫-E N w≤ f (meanStart X n M w)) :
    rowPairs (J.live w) (fun M N ↦ |⟪lagVector X n M w,lagResidual G P X n N w⟫|) ≤
      rowPairs (J.live w) (fun M N ↦ ⟪lagVector X n M w,noiseMean G P X n N w⟫)+∑ N∈J.live w,supportCost X n N C E w := by
  have hp (i) (hi : i∈J.live w) : 0 < i := ((J.mem_live w i).mp hi).1.1
  have hv i (hi : i∈J.live w) : X n w-meanStart X n i w=sqrt i • lagVector X n i w := by
    simp [lagVector,smul_smul,(sqrt_pos.mpr (Nat.cast_pos.mpr (hp i hi))).ne']
  have hra := distinct_rows_absolute (J.live w) hsep hp f (X n w) _ _ _ _ _ _ _ hω hC hE hv hh hu hl
  have hs := pair_self_lower (J.live w) (fun i ↦ lagVector X n i w)
  simp only [lagResidual,inner_sub_right,rowPairs,sum_sub_distrib,sum_add_distrib] at hra
  simp only [lagResidual,inner_sub_right,rowPairs,supportCost,sum_add_distrib,← sum_div,← mul_sum]
  linarith only [hra,hs]

/-- The local moment budget comprises the surviving dependent terminal
product, the individual square, and the two support errors. No absolute-
or signed-pair bound is taken as input. -/
theorem conditional_original_pairs (J : GridRecords G n) (X : ℕ → Ω → Euc d)
    (hXm : ∀ i≤n,Measurable[G i] (X i)) (hX : ∀ i≤n,MemLp (X i) 2 P)
    (hsep : ∀ w,separated (J.live w)) (f : Euc d → ℝ) (ω h C E : ℕ → Ω → ℝ)
    (hω : ∀ w,∀ i ∈ J.live w, 0 < ω i w ∧ ω i w ≤ i)
    (hC : ∀ w,∀ i ∈ J.live w, 0 ≤ C i w) (hE : ∀ w,∀ i ∈ J.live w, 0 ≤ E i w)
    (hh : ∀ w,∀ M∈J.live w,∀ N∈J.live w,N<M → h M w≤h N w)
    (hu : ∀ᵐ w ∂P,∀ M∈J.live w,f (meanStart X n M w)≤h M w+C M w)
    (hl : ∀ᵐ w ∂P,∀ M∈J.live w,∀ N∈J.live w,N<M →
      h N w+⟪(sqrt N/ω N w) • lagResidual G P X n N w,meanStart X n M w-X n w⟫-E N w≤ f (meanStart X n M w))
    (herr : ∀ N∈Finset.Icc 1 n,Integrable (fun w ↦ C N w+E N w) P)
    (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w : WithTop ℕ)))
    (hstart : ∀ s w M,M∈J.grid s w → τ w≤s)
    (K : ℝ) (hK : 0≤K) (cap : ℕ) (hcap : ∀ w,(J.live w).card≤cap)
    (hcharge : ∀ N∈Finset.Icc 1 n,∀ s,∀ᵐ w ∂P,N∈J.grid s w →
      P[terminalCost G P X n N+supportCost X n N C E | G s] w≤K) :
    P[fun w ↦ rowPairs (J.live w) (fun M N ↦ |⟪lagVector X n M w,lagResidual G P X n N w⟫|) |
      hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ K*(cap:ℝ) := by
  let A w := rowPairs (J.live w) (fun M N ↦ |⟪lagVector X n M w,lagResidual G P X n N w⟫|)
  let B w := rowPairs (J.live w) (fun M N ↦ ⟪lagVector X n M w,noiseMean G P X n N w⟫)
  let D w := ∑ N∈J.live w, supportCost X n N C E w
  let T w := ∑ N∈J.live w, terminalCost G P X n N w
  have hv N (hn : N≤n) := lagVector_memLp X hX hn
  have hm N (hn : N≤n) := noiseMean_memLp (G:=G) X hX hn
  have hiA : Integrable A P := J.live_pair_integrable _ (fun N hn M hM ↦ inner_abs_integrable
    (hv M (Finset.mem_Icc.mp hM).2) ((hm N (Finset.mem_Icc.mp hn).2).sub (hv N (Finset.mem_Icc.mp hn).2)))
  have hiB : Integrable B P := J.live_pair_integrable _ (fun N hn M hM ↦ signed_inner_integrable
    (hv M (Finset.mem_Icc.mp hM).2) (hm N (Finset.mem_Icc.mp hn).2))
  have hiD N (hN : N∈Finset.Icc 1 n) : Integrable (supportCost X n N C E) P :=
    (((memLp_two_iff_integrable_sq_norm (hv N (Finset.mem_Icc.mp hN).2).aestronglyMeasurable).mp
      (hv N (Finset.mem_Icc.mp hN).2)).div_const 2).add ((herr N hN).const_mul 6)
  have hiT N (hN : N∈Finset.Icc 1 n) := terminalCost_integrable (G:=G) X hX (Finset.mem_Icc.mp hN).2
  have hmono : A≤ᵐ[P] B+D := by
    filter_upwards [hu,hl] with w h1 h2
    exact J.residual_abs_le_signed X w (hsep w) f ω h C E (hω w) (hC w) (hE w) (hh w) h1 h2
  have hid : Integrable D P := J.live_integrable _ hiD
  have hit : Integrable T P := J.live_integrable _ hiT
  have hfirst := condExp_mono (m:=hτ.measurableSpace) hiA (hiB.add hid) hmono
  have hsecond := J.conditional_signed_pairs X hXm hX hsep τ hτ hstart
  have hlast := J.stopped_opening_charge (fun N ↦ terminalCost G P X n N+supportCost X n N C E)
    K hK cap hcap τ hτ hstart (fun N hn ↦ (hiT N hn).add (hiD N hn)) hcharge
  have he : (fun w ↦ ∑ N∈J.live w,(terminalCost G P X n N+supportCost X n N C E) w)=T+D := by
    ext w; simp [T,D,sum_add_distrib]
  rw [he] at hlast
  filter_upwards [hfirst,hsecond,hlast,condExp_add hiB hid hτ.measurableSpace,condExp_add hit hid hτ.measurableSpace]
    with w h1 h2 h3 h4 h5
  change P[A | hτ.measurableSpace] w≤_
  change P[B | hτ.measurableSpace] w≤P[T | hτ.measurableSpace] w at h2
  rw [h4] at h1; rw [h5] at h3
  exact h1.trans ((add_le_add h2 le_rfl).trans h3)
end GridRecords
end LastIterate.Refinement
