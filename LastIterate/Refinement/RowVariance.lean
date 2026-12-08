module
public import LastIterate.Refinement.ScalarVariance
/-! Conditional orthogonality for the two *original* scalar noise sums in
the row errors. The comparison proximal point is known at the left date
of the lag, not necessarily at the earlier opening of its grid. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℕ mΩ} {H : Set (Euc d)} {F : Euc d → ℝ}
@[expose] noncomputable def scalarRowSum (G : Filtration ℕ mΩ) (P : Measure Ω) (X : ℕ → Ω → Euc d)
    (a k : ℕ) (c : ℕ → ℝ) (q : Ω → Euc d) (w : Ω) : ℝ :=
  ∑ j∈range k,c j*⟪innovation G P X (a+j) w,X (a+j) w-q w⟫

theorem anchored_variance (X : ℕ → Ω → Euc d) (hm : ∀ i≤n,Measurable[G i] (X i))
    (hX : ∀ i≤n,MemLp (X i) 2 P) (hξ : ∀ i<n,∀ᵐ w ∂P,‖innovation G P X i w‖≤2)
    {s a k : ℕ} (hsa : s≤a) (hak : a+k≤n) (c : ℕ → ℝ) (hc : ∀ j<k,|c j|≤1)
    (q : Ω → Euc d) (hq : Measurable[G a] q) (R : Ω → ℝ) (hR : Integrable (fun w ↦ R w^2) P)
    (hQR : ∀ j<k,∀ᵐ w ∂P,‖X (a+j) w-q w‖≤R w) :
    P[fun w ↦ (scalarRowSum G P X a k c q w)^2 | G s] ≤ᵐ[P]
      fun w ↦ (k:ℝ)*4*P[fun w ↦ R w^2 | G s] w := by
  let V j w := c j • (X (a+j) w-q w)
  let g j w := ⟪V j w,innovation G P X (a+j) w⟫
  have hV j (hj : j<k) : Measurable[G (a+j)] (V j) :=
    ((hm _ (by omega)).sub (hq.mono (G.mono (Nat.le_add_right ..)) le_rfl)).const_smul (c j)
  have hξm j (hj : j<k) : Measurable[G (a+j+1)] (innovation G P X (a+j)) := by
    have ht : Measurable[G (a+j+1)] (P[motionStep X (a+j) | G (a+j)]) :=
      stronglyMeasurable_condExp.measurable.mono (G.mono (Nat.le_succ _)) le_rfl
    exact ht.sub (((hm _ (by omega)).mono (G.mono (Nat.le_succ _)) le_rfl).sub (hm _ (by omega)))
  have hgm j (hj : j<k) : Measurable[G (a+j+1)] (g j) :=
    (((hV j hj).mono (G.mono (Nat.le_succ _)) le_rfl).stronglyMeasurable.inner (𝕜:=ℝ)
      (hξm j hj).stronglyMeasurable).measurable
  let B w := 4*R w^2
  have hB : Integrable B P := hR.const_mul 4
  have hdom j (hj : j<k) : ∀ᵐ w ∂P,g j w^2≤B w := by
    filter_upwards [hQR j hj,hξ (a+j) (by omega)] with w hq hnoise
    have h1 : ‖V j w‖≤R w := by
      rw [show V j w=c j • (X (a+j) w-q w) from rfl,norm_smul,Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_right (hc _ hj) (norm_nonneg _)).trans_eq (one_mul _)).trans hq
    have h2 := (abs_real_inner_le_norm (V j w) _).trans (mul_le_mul h1 hnoise (norm_nonneg _) ((norm_nonneg _).trans hq))
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    dsimp [g,B]; rw [sq_abs] at h3; linarith only [h3]
  have hgi j (hj : j<k) : MemLp (g j) 2 P := by
    have hme : AEStronglyMeasurable (g j) P := ((hgm j hj).mono (G.le _) le_rfl).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hme).mpr
    exact hB.mono' (hme.pow 2) ((hdom j hj).mono (fun w hw ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hw))
  have hgz j (hj : j<k) : P[g j | G (a+j)]=ᵐ[P] 0 := by
    have hi := innovation_memLp (G:=G) X hX (by omega : a+j<n)
    have h : P[g j | G (a+j)]=ᵐ[P] fun w ↦ ⟪V j w,P[innovation G P X (a+j) | G (a+j)] w⟫ :=
      condExp_bilin_of_stronglyMeasurable_left (μ:=P) (innerSL ℝ) (hV j hj).stronglyMeasurable
      ((hgi j hj).integrable (by norm_num)) (hi.integrable (by norm_num))
    filter_upwards [h,innovation_centered (G:=G) X hX (by omega : a+j<n)] with w h1 h2
    simpa [h2] using h1
  have he := conditional_scalar_variance g k hsa hgm hgi hgz B hB hdom
  have e w : scalarRowSum G P X a k c q w=∑ j∈range k,g j w := by
    unfold scalarRowSum; apply sum_congr rfl; intro j _
    dsimp [g,V]; rw [real_inner_smul_left,real_inner_comm]
  simp_rw [e]
  have hfac := condExp_smul (μ:=P) (4:ℝ) (fun w ↦ R w^2) (G s)
  filter_upwards [he,hfac] with w hw hf
  change P[B | G s] w=4*P[fun w ↦ R w^2 | G s] w at hf
  rw [hf] at hw; linarith only [hw]

@[expose] noncomputable def rowRadius (o : ProxObjective H F) (X : ℕ → Ω → Euc d) (n N : ℕ) (w : Ω) : ℝ :=
  lagDiameter X n N w+o.proxDisplacement N (X (n-N) w)

/-- Both martingales with their own weights and comparison, tested back at
the opening date s. For the source premise E_s R² ≤ C N, this gives C uN
and C N²; no independence of the terminal diameter or of the proximal
point from the preceding samples is assumed. -/
theorem both_row_variances (o : ProxObjective H F) (X : ℕ → Ω → Euc d)
    (hm : ∀ i≤n,Measurable[G i] (X i)) (hX : ∀ i≤n,MemLp (X i) 2 P)
    (hξ : ∀ i<n,∀ᵐ w ∂P,‖innovation G P X i w‖≤2)
    {s N : ℕ} (hp : 0<N) (hsN : s+N≤n) (hR : Integrable (fun w ↦ (rowRadius o X n N w)^2) P) :
    let a := n-N
    let u := (N+1)/2
    let p w := o.prox (u:ℝ) (by exact_mod_cast (show 0<u by dsimp [u]; omega)) (X a w)
    let R := rowRadius o X n N
    (P[fun w ↦ (scalarRowSum G P X a u (fun _ ↦ 1) p w)^2 | G s] ≤ᵐ[P]
      fun w ↦ (u:ℝ)*4*P[fun v ↦ R v^2 | G s] w) ∧
    (P[fun w ↦ (scalarRowSum G P X a N (runningWeight N) (X a) w)^2 | G s] ≤ᵐ[P]
      fun w ↦ (N:ℝ)*4*P[fun v ↦ R v^2 | G s] w) := by
  intro a u p R
  have hu : 0<(u:ℝ) := Nat.cast_pos.mpr (by dsimp [u]; omega)
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr hp
  have huN : u≤N := by dsimp [u]; omega
  have hsa : s≤a := by dsimp [a]; omega
  have han : a+N≤n := by dsimp [a]; omega
  have hxa := hm a (by omega)
  have hpm : Measurable[G a] p := (o.prox_and_residual_lipschitz hu).1.continuous.measurable.comp hxa
  have hr0 w : 0≤o.proxDisplacement N (X a w) := by rw [o.proxDisplacement_eq hN]; exact norm_nonneg _
  constructor
  · apply anchored_variance X hm hX hξ hsa (by omega) _ (by simp) p hpm R hR
    intro j hj
    apply Eventually.of_forall; intro w
    have ht := norm_sub_le_norm_sub_add_norm_sub (X (a+j) w) (X a w) (p w)
    have hpro := o.proxDisplacement_mono hu (Nat.cast_le.mpr huN) (X a w)
    rw [o.proxDisplacement_eq hu] at hpro
    exact ht.trans (add_le_add (lagDiameter_spec X n N w (by omega : j≤N)) hpro)
  · have hc j (_ : j<N) : |runningWeight N j|≤1 := by
      rw [abs_of_nonneg (by dsimp [runningWeight]; positivity : 0≤runningWeight N j)]; exact min_le_left ..
    apply anchored_variance X hm hX hξ hsa han _ hc _ hxa R hR
    intro j hj; exact .of_forall (fun w ↦ (lagDiameter_spec X n N w hj.le).trans
      (le_add_of_nonneg_right (hr0 w)))
end LastIterate.Refinement
