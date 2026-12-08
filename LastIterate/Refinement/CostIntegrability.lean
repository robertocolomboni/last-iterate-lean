module
public import LastIterate.Refinement.RowBudget
/-! Integrability of the two row errors is proved, not imposed as a local
tail assumption. In particular L² suffices for the starting proximal point.
-/
public section
namespace LastIterate.Refinement
open Set Real Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℕ mΩ} {H : Set (Euc d)} {F : Euc d → ℝ}

theorem prox_memLp (o : ProxObjective H F) {u : ℝ} (hu : 0<u) {A : Ω → Euc d}
    (hm : Measurable A) (hA : MemLp A 2 P) : MemLp (fun w ↦ o.prox u hu (A w)) 2 P := by
  let hL := (o.prox_and_residual_lipschitz hu).1
  apply (hA.norm.add (memLp_const ‖o.prox u hu 0‖)).mono' (hL.continuous.measurable.comp hm).aestronglyMeasurable
  apply Eventually.of_forall; intro w
  have h := hL.norm_sub_le (A w) 0
  simp only [sub_zero,NNReal.coe_one,one_mul] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h le_rfl)

omit [IsProbabilityMeasure P] in
theorem scalarRowSum_memLp (X : ℕ → Ω → Euc d) (hX : ∀ i≤n,MemLp (X i) 2 P)
    (hξ : ∀ i<n,∀ᵐ w ∂P,‖innovation G P X i w‖≤2)
    {a k : ℕ} (hak : a+k≤n) (c : ℕ → ℝ) (q : Ω → Euc d) (hq : MemLp q 2 P) :
    MemLp (scalarRowSum G P X a k c q) 2 P := by
  apply memLp_finsetSum; intro j hj
  have hj := mem_range.mp hj
  have ht : a+j<n := by omega
  have hV := (hX _ ht.le).sub hq
  have hM := (innovation_memLp (G:=G) X hX ht).aestronglyMeasurable.inner (𝕜:=ℝ) hV.aestronglyMeasurable
  apply MemLp.const_smul (f:=fun w ↦ ⟪innovation G P X (a+j) w,X (a+j) w-q w⟫) _ (c j)
  apply (hV.norm.const_smul (2:ℝ)).mono' hM
  filter_upwards [hξ (a+j) ht] with w hw
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

theorem scalar_lag_memLp (o : ProxObjective H F) (X : ℕ → Ω → Euc d)
    (hm : ∀ i≤n,Measurable (X i)) (hX : ∀ i≤n,MemLp (X i) 2 P)
    (hξ : ∀ i<n,∀ᵐ w ∂P,‖innovation G P X i w‖≤2) {N : ℕ} (hp : 0<N) (hn : N≤n) :
    MemLp (upperScalar o G P X n N hp) 2 P ∧ MemLp (lowerScalar G P X n N) 2 P := by
  have ha := hX (n-N) (Nat.sub_le ..)
  refine ⟨scalarRowSum_memLp X hX hξ (by omega : n-N+(N+1)/2≤n) _ _
    (prox_memLp o (Nat.cast_pos.mpr (by omega : 0<(N+1)/2)) (hm _ (Nat.sub_le ..)) ha),
    scalarRowSum_memLp X hX hξ (by omega : n-N+N≤n) _ _ ha⟩

theorem row_errors_integrable (o : ProxObjective H F) (X : ℕ → Ω → Euc d)
    (hm : ∀ i≤n,Measurable (X i)) (hX : ∀ i≤n,MemLp (X i) 2 P)
    (hξ : ∀ i<n,∀ᵐ w ∂P,‖innovation G P X i w‖≤2) {N : ℕ} (hp : 0<N) (hn : N≤n) :
    Integrable (upperRowError o G P X n N) P ∧ Integrable (lowerRowError G P X n N) P := by
  let u := (N+1)/2
  have hu : 0<(u:ℝ) := Nat.cast_pos.mpr (by dsimp [u]; omega)
  obtain ⟨hiA,hiB⟩ := scalar_lag_memLp o X hm hX hξ hp hn
  have hiD := lagDiameter_memLp X hm hX hn
  have hiv := lagVector_memLp X hX hn
  have him := noiseMean_memLp (G:=G) X hX hn
  have hiy : MemLp (lagResidual G P X n N) 2 P := him.sub hiv
  have hiT := (hX (n-N) (Nat.sub_le ..)).sub (hX n le_rfl)
  have hsq {f : Ω → Euc d} (hf : MemLp f 2 P) : Integrable (fun w ↦ ‖f w‖^2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hD2 := (memLp_two_iff_integrable_sq hiD.aestronglyMeasurable).mp hiD
  have h₁ := (((hsq hiT).div_const (2*((u:ℝ)-N/8))).add (integrable_const 1)).add
    (((hiA.integrable (by norm_num)).abs).div_const (u:ℝ))
  have h₂ := (((hD2.const_mul 16).div_const (N:ℝ)).add (integrable_const (1/2:ℝ))).add
    (((((hiy.norm.integrable_mul hiD).const_mul (sqrt N)).add (hiB.integrable (by norm_num)).abs).add
       ((hD2.add (integrable_const (N:ℝ))).div_const 2)).div_const (rowWeight N))
  constructor
  · change Integrable (fun w ↦ upperRowError o G P X n N w) P
    simpa [upperRowError,upperScalar,scalarRowSum,show 0<(((N+1)/2:ℕ):ℝ) from hu,u,Pi.add_def] using h₁
  · change Integrable (fun w ↦ lowerRowError G P X n N w) P
    simpa [lowerRowError,lowerScalar,scalarRowSum,mul_assoc,Pi.add_def] using h₂
end LastIterate.Refinement
