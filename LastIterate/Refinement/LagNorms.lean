module
public import LastIterate.Refinement.RowVariance
/-! Norm and measurability facts at the actual terminal/state average
which justify summing the local population-row moments. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Set (Euc d)} {F : Euc d → ℝ}

omit mΩ in
theorem meanStart_distance (X : ℕ → Ω → Euc d) {N : ℕ} (hp : 0<N) (w : Ω) :
    ‖GridRecords.meanStart X n N w-X (n-N) w‖≤lagDiameter X n N w := by
  let u := (N+1)/2
  let a := n-N
  have hu : 0<(u:ℝ) := Nat.cast_pos.mpr (by dsimp [u]; omega)
  have he : GridRecords.meanStart X n N w-X a w=
      (u:ℝ)⁻¹ • ∑ j∈range u,(X (a+j) w-X a w) := by
    rw [sum_sub_distrib,smul_sub,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hu.ne',one_smul]
    rfl
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le),← div_eq_inv_mul,div_le_iff₀ hu]
  apply (norm_sum_le ..).trans
  have h := sum_le_sum (s:=range u) (fun j hj ↦ lagDiameter_spec X n N w (by have := mem_range.mp hj; dsimp [u] at this; omega : j≤N))
  simpa [a,mul_comm] using h

omit mΩ in
theorem lagVector_diameter (X : ℕ → Ω → Euc d) {N : ℕ} (hp : 0<N) (hn : N≤n) (w : Ω) :
    ‖lagVector X n N w‖≤2*lagDiameter X n N w/sqrt N := by
  have hpos : 0<sqrt (N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have h := norm_sub_le_norm_sub_add_norm_sub (X n w) (X (n-N) w) (GridRecords.meanStart X n N w)
  rw [norm_sub_rev (X (n-N) w)] at h
  have hl := lagDiameter_spec X n N w (le_refl N)
  rw [Nat.sub_add_cancel hn] at hl
  rw [lagVector,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by linarith only [h,hl,meanStart_distance (n:=n) X hp w]) hpos.le

omit [IsProbabilityMeasure P] in
theorem lagDiameter_memLp (X : ℕ → Ω → Euc d) (hm : ∀ i≤n,Measurable (X i)) (hX : ∀ i≤n,MemLp (X i) 2 P)
    {N : ℕ} (hn : N≤n) : MemLp (lagDiameter X n N) 2 P := by
  let a := n-N
  have hf j (hj : j≤N) : MemLp (fun w ↦ ‖X (a+j) w-X a w‖) 2 P :=
    ((hX _ (by dsimp [a]; omega)).sub (hX _ (Nat.sub_le ..))).norm
  have hme : Measurable (lagDiameter X n N) := Finset.measurable_range_sup''
    (fun i (hi : i≤N) ↦ ((hm (a+i) (by dsimp [a]; omega)).sub (hm a (Nat.sub_le ..))).norm)
  have hsum := memLp_finsetSum (range (N+1)) (fun j hj ↦ hf j (by have := mem_range.mp hj; omega))
  apply hsum.mono' hme.aestronglyMeasurable
  apply Eventually.of_forall; intro w
  rw [Real.norm_of_nonneg ((norm_nonneg _).trans (lagDiameter_spec X n N w (Nat.zero_le N)))]
  apply Finset.sup'_le; intro j hj
  exact single_le_sum (fun i _ ↦ norm_nonneg (X (a+i) w-X a w)) hj

theorem rowRadius_memLp (o : ProxObjective H F) (X : ℕ → Ω → Euc d) (hm : ∀ i≤n,Measurable (X i)) (hX : ∀ i≤n,MemLp (X i) 2 P)
    {N : ℕ} (hp : 0<N) (hn : N≤n) : MemLp (rowRadius o X n N) 2 P := by
  let a := n-N
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr hp
  have hLip := o.proxDisplacement_lipschitz hN
  have hme := hLip.continuous.measurable.comp (hm a (Nat.sub_le ..))
  have hpr : MemLp (fun w ↦ o.proxDisplacement N (X a w)) 2 P := by
    apply ((hX a (Nat.sub_le ..)).norm.add (memLp_const (‖o.proxDisplacement N (0:Euc d)‖))).mono' hme.aestronglyMeasurable
    apply Eventually.of_forall; intro w
    have h₁ := hLip.norm_sub_le (X a w) 0
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (o.proxDisplacement N (X a w)) (o.proxDisplacement N 0) 0
    simp only [sub_zero,NNReal.coe_one,one_mul] at h₁
    simp only [sub_zero] at h₂
    change ‖o.proxDisplacement N (X a w)‖≤‖X a w‖+‖o.proxDisplacement N 0‖
    linarith only [h₁,h₂]
  exact (lagDiameter_memLp X hm hX hn).add hpr
end LastIterate.Refinement
