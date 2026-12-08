module
public import LastIterate.Refinement.RunGrids
/-! Exact quartic expansion, predictable linear cancellation, and conditional
affine recursion for the source's weighted vector martingale, 3486–3490. -/
public section
namespace LastIterate.Refinement
open Set MeasureTheory ProbabilityTheory Filter Real Finset
open scoped BigOperators RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem square_update (u v : Euc d) (h : ‖v‖≤2) :
    ‖u+v‖^2 ≤ ‖u‖^2+4+⟪(2:ℝ) • u,v⟫ := by
  rw [norm_add_sq_real,real_inner_smul_left]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem quartic_update (u v : Euc d) (h : ‖v‖≤2) :
    ‖u+v‖^4 ≤ ‖u‖^4+40*‖u‖^2+40+⟪(4*‖u‖^2) • u,v⟫ := by
  let t := ⟪u,v⟫
  have ht : |t|≤2*‖u‖ := (abs_real_inner_le_norm u v).trans (by nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg u)])
  have ht2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs] at ht2
  have hv2 := pow_le_pow_left₀ (norm_nonneg v) h 2
  have hv4 := pow_le_pow_left₀ (norm_nonneg v) h 4
  have he := norm_add_sq_real u v
  change ‖u+v‖^2=‖u‖^2+2*t+‖v‖^2 at he
  rw [show ‖u+v‖^4=(‖u+v‖^2)^2 by ring,he,real_inner_smul_left]
  change _ ≤ ‖u‖^4+40*‖u‖^2+40+(4*‖u‖^2)*t
  nlinarith only [sq_nonneg (2*t-‖v‖^2),mul_le_mul_of_nonneg_left hv2 (sq_nonneg ‖u‖),ht2,hv4]

/-- Abstract the repeated use of the tower and linearity; the linear noise
is removed at its OWN date t, and the result tested back at the start. -/
theorem charge_recursion {K : Filtration ℕ mΩ} {s t : ℕ} (hst : s≤t)
    {Y Z T : Ω → ℝ} {U g : Ω → Euc d} {c b : ℝ}
    (hYi : Integrable Y P) (hZi : Integrable Z P) (hTi : Integrable T P)
    (hU : MemLp U 2 P) (hUm : Measurable[K t] U) (hg : MemLp g 2 P) (hctr : P[g | K t] =ᵐ[P] 0)
    (hdom : ∀ᵐ w ∂P, Z w ≤ Y w+c*T w+b+⟪U w,g w⟫) :
    ∀ᵐ w ∂P, P[Z | K s] w ≤ P[Y | K s] w+c*P[T | K s] w+b := by
  let A w := ⟪U w,g w⟫
  have hAi : Integrable A P := signed_inner_integrable hU hg
  have hp : P[A | K t] =ᵐ[P] fun w ↦ ⟪U w,P[g | K t] w⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hUm.stronglyMeasurable hAi (hg.integrable (by norm_num))
  have hz : P[A | K t] =ᵐ[P] 0 := by filter_upwards [hp,hctr] with w h₁ h₂; simpa [h₂] using h₁
  have hz' := (condExp_condExp_of_le (μ:=P) (f:=A) (K.mono hst) (K.le t)).symm.trans (condExp_congr_ae (m:=K s) hz)
  rw [condExp_zero] at hz'
  let B : Ω → ℝ := fun _ ↦ b
  let Q := Y+c • T
  have hqi : Integrable Q P := hYi.add (hTi.smul c)
  have hbi : Integrable B P := integrable_const b
  change Z ≤ᵐ[P] Q+B+A at hdom
  have h := condExp_mono (m:=K s) hZi ((hqi.add hbi).add hAi) hdom
  filter_upwards [h,condExp_add (hqi.add hbi) hAi (K s),condExp_add hqi hbi (K s),condExp_add hYi (hTi.smul c) (K s),
    condExp_smul (μ:=P) c T (K s),hz'] with w hw h₁ h₂ h₃ h₄ h₅
  change P[Z | K s] w ≤ P[Q+B+A | K s] w at hw
  change P[Q | K s] w=_ at h₃
  rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,Pi.add_apply,h₄,Pi.smul_apply,h₅,Pi.zero_apply,add_zero,
    show P[B | K s] = B from condExp_const (K.le s) b] at hw
  exact hw

@[expose] noncomputable def blockSum (g : ℕ → Ω → Euc d) (a k : ℕ) (w : Ω) : Euc d :=
  ∑ j ∈ range k,g (a+j) w

omit mΩ in
theorem blockSum_succ (g : ℕ → Ω → Euc d) (a k : ℕ) (w : Ω) :
    blockSum g a (k+1) w=blockSum g a k w+g (a+k) w := by simp [blockSum,sum_range_succ]
omit mΩ in
@[simp] theorem blockSum_zero (g : ℕ → Ω → Euc d) (a : ℕ) (w : Ω) : blockSum g a 0 w=0 := by simp [blockSum]
theorem blockSum_adapted {K : Filtration ℕ mΩ} (g : ℕ → Ω → Euc d) {n a k : ℕ} (hn : a+k≤n)
    (hg : ∀ t<n,Measurable[K (t+1)] (g t)) : Measurable[K (a+k)] (blockSum g a k) := by
  apply Finset.measurable_sum; intro j hj
  have := Finset.mem_range.mp hj
  exact (hg _ (by omega)).mono (K.mono (by omega)) le_rfl
omit [IsProbabilityMeasure P] in
theorem blockSum_bound (g : ℕ → Ω → Euc d) {n a k : ℕ} (hn : a+k≤n) (hg : ∀ t<n,∀ᵐ w ∂P,‖g t w‖≤2) :
    ∀ᵐ w ∂P,‖blockSum g a k w‖≤2*k := by
  have hall := (Finset.eventually_all (Finset.range k)).mpr (fun j hj ↦ hg (a+j) (by have := Finset.mem_range.mp hj; omega))
  filter_upwards [hall] with w hw
  exact (norm_sum_le ..).trans (by simpa [mul_comm] using Finset.sum_le_sum hw)
end LastIterate.Refinement
