module
public import LastIterate.Refinement.EnergyPath
/-! Finite, integrable realized-energy sums. In particular no
conditional-expectation monotonicity on a nonintegrable variable. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter
open scoped BigOperators Classical RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {G : Filtration ℕ mΩ} {H : Set (Euc d)} {f : Euc d → ℝ}
namespace IntervalRecords
theorem energy_fixed (J : IntervalRecords G n) (h : ℕ → Ω → ℝ) (w : Ω) :
    J.energy h w = ∑ s∈range (n+1),∑ p∈(Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n),
      {u | J.pick s u=some p}.indicator (fun u ↦ h p.1 u-h p.2 u) w := by
  simp only [energy,dates,sum_filter]
  apply sum_congr rfl; intro s _
  cases he : J.pick s w with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
    symm; apply sum_eq_zero; intro p _; apply indicator_of_notMem
    simpa using (show J.pick s w≠some p by simp [he])
  | some p =>
    obtain ⟨l,k⟩ := p
    obtain ⟨hl,hlk,hs⟩ := J.valid _ _ _ _ he
    have hp : (l,k)∈(Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n) := by simp only [mem_product,Finset.mem_Icc]; omega
    simp only [he,Option.isSome_some,ite_true,energyAt]
    rw [sum_eq_single_of_mem (l,k) hp]
    · rw [indicator_of_mem (show w∈{u | J.pick s u=some (l,k)} from he)]
    · intro q _ hq; apply indicator_of_notMem; intro h
      exact hq (Option.some.inj (h.symm.trans he))

theorem energy_integrable (J : IntervalRecords G n) (h : ℕ → Ω → ℝ)
    (hi : ∀ l k,0<l → l≤k → k≤n → Integrable (fun w ↦ h l w-h k w) P) : Integrable (J.energy h) P := by
  have he := funext (J.energy_fixed h)
  rw [he]; apply integrable_finsetSum; intro s _
  apply integrable_finsetSum; rintro ⟨l,k⟩ hp
  obtain ⟨hl,hk⟩ := Finset.mem_product.mp hp
  by_cases hlk : l≤k
  · exact (hi l k (Finset.mem_Icc.mp hl).1 hlk (Finset.mem_Icc.mp hk).2).indicator (G.le _ _ (J.revealed s l k))
  · have he : {u | J.pick s u=some (l,k)}=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun w hw ↦ hlk (J.valid _ _ _ _ hw).2.1)
    simp [he]

theorem matrix_integrable (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (v y : ℕ → Ω → Euc d)
    (hv : ∀ N≤n, Measurable (v N)) (hy : ∀ N≤n, Measurable (y N))
    (hc : ∀ w s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l) :
    Integrable (fun w ↦ ∑ N∈J.children R w,|⟪truncate R (v (N*R^2) w),truncate R (y N w)⟫|) P := by
  let Q N w := |⟪truncate R (v (N*R^2) w),truncate R (y N w)⟫|
  let V N := if N*R^2≤n then Q N else (0:Ω → ℝ)
  have eq w : (∑ N∈J.children R w,Q N w)=∑ N∈(J.derived (childPayload R) (child_in_interval hR)).live w,V N w := by
    rw [J.child_live hR]; apply sum_congr rfl; intro N hh
    have hM := (((J.grids R hR).mem_live w _).mp (J.exact_neighbors hR w (hc w) hh).2.1).1.2
    simp [V,hM]
  change Integrable (fun w ↦ ∑ N∈J.children R w,Q N w) P
  simp_rw [eq]
  apply GridRecords.live_integrable
  intro N hh; by_cases hM : N*R^2≤n
  · rw [show V N=Q N from ite_eq_left hM]
    apply (integrable_const ((R:ℝ)^2)).mono'
    · exact (((trunc_measurable R).comp (hv _ hM)).aestronglyMeasurable.inner (𝕜:=ℝ)
        ((trunc_measurable R).comp (hy _ (Finset.mem_Icc.mp hh).2)).aestronglyMeasurable).norm
    · apply Eventually.of_forall; intro w
      change ‖|⟪_,_⟫|‖≤(R:ℝ)^2
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_truncate_le (Nat.cast_nonneg R) _) (norm_truncate_le (Nat.cast_nonneg R) _) (norm_nonneg _) (Nat.cast_nonneg R)).trans_eq (pow_two _).symm)
  · simp [V,hM]
end IntervalRecords
end LastIterate.Refinement
