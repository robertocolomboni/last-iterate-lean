module

public import LastIterate.Forecast.BlockMGF

/-! Conditional product and moment estimates for chronological blocks. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The factors may be dependent. Only the next block's conditional mean
given the start of that block is used. -/
theorem condExp_chronological_product (ℱ : Filtration ℕ mΩ) (u : ℕ → ℕ) (L : ℕ)
    (hu : ∀ i < L, u i ≤ u (i+1)) (X : ℕ → Ω → ℝ) {B C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ i < L, Measurable[ℱ (u (i+1))] (X i)) (h₀ : ∀ i < L, ∀ w, 0 ≤ X i w)
    (hcap : ∀ i < L, ∀ᵐ w ∂P, X i w ≤ B)
    (hmgf : ∀ i < L, P[X i | ℱ (u i)] ≤ᵐ[P] fun _ ↦ C) :
    P[fun w ↦ ∏ i ∈ Finset.range L, X i w | ℱ (u 0)] ≤ᵐ[P] fun _ ↦ C^L := by
  let A := fun l (w : Ω) ↦ ∏ i ∈ Finset.range l, X i w
  have hua (i j : ℕ) (hij : i≤j) (hj : j≤L) : u i≤u j := by
    induction j with
    | zero => simp [show i=0 by omega]
    | succ j ih =>
      obtain rfl | hlt := hij.eq_or_lt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hu j (by omega))
  have hAm (l) (hl : l≤L) : Measurable[ℱ (u l)] (A l) :=
    Finset.measurable_prod _ (fun i hi ↦ (hX i ((Finset.mem_range.mp hi).trans_le hl)).mono
      (ℱ.mono (hua (i+1) l (Finset.mem_range.mp hi) hl)) le_rfl)
  have hAp (l) (hl : l≤L) (w) : 0 ≤ A l w :=
    Finset.prod_nonneg (fun i hi ↦ h₀ i ((Finset.mem_range.mp hi).trans_le hl) w)
  have hAc (l) (hl : l≤L) : ∀ᵐ w ∂P, A l w ≤ B^l := by
    have hc (i : {i : ℕ // i<L}) := hcap i i.2
    filter_upwards [ae_all_iff.mpr hc] with w hw
    simpa using Finset.prod_le_prod₀ (s := Finset.range l)
      (fun i hi ↦ h₀ i ((Finset.mem_range.mp hi).trans_le hl) w)
      (fun i hi ↦ hw ⟨i,(Finset.mem_range.mp hi).trans_le hl⟩)
  have hAi (l) (hl : l≤L) : Integrable (A l) P := by
    apply (integrable_const (B^l)).mono' ((hAm l hl).mono (ℱ.le _) le_rfl).aestronglyMeasurable
    exact (hAc l hl).mono fun w hw ↦ by simpa [Real.norm_of_nonneg (hAp l hl w)] using hw
  have hc (l) (hl : l≤L) : P[A l | ℱ (u 0)] ≤ᵐ[P] fun _ ↦ C^l := by
    induction l with
    | zero =>
      simp [A,condExp_const (ℱ.le _)]
      exact Filter.EventuallyLE.rfl
    | succ l ih =>
      have hlt : l<L := by omega
      have hle : l≤L := hlt.le
      have he : A (l+1) = A l*X l := by funext w;simp [A,Finset.prod_range_succ]
      have hXi : Integrable (X l) P := by
        apply (integrable_const B).mono' ((hX l hlt).mono (ℱ.le _) le_rfl).aestronglyMeasurable
        exact (hcap l hlt).mono fun w hw ↦ by simpa [Real.norm_of_nonneg (h₀ l hlt w)] using hw
      have hAYi : Integrable (A l*X l) P := he ▸ hAi (l+1) hl
      have hp := condExp_mul_of_stronglyMeasurable_left (μ := P) (hAm l hle).stronglyMeasurable hAYi hXi
      have hs : P[A (l+1) | ℱ (u l)] ≤ᵐ[P] C • A l := by
        rw [he]
        filter_upwards [hp,hmgf l hlt] with w h₁ h₂
        rw [h₁]
        exact (mul_le_mul_of_nonneg_left h₂ (hAp l hle w)).trans_eq (mul_comm ..)
      have hm := condExp_mono (m := ℱ (u 0)) integrable_condExp ((hAi l hle).smul C) hs
      have ht := condExp_condExp_of_le (f := A (l+1)) (μ := P)
        (ℱ.mono (hua 0 l (Nat.zero_le _) hle)) (ℱ.le (u l))
      filter_upwards [ht,hm,condExp_smul (μ := P) C (A l) (ℱ (u 0)),ih hle]
        with w h₁ h₂ h₃ h₄
      rw [h₁,h₃] at h₂
      exact h₂.trans ((mul_le_mul_of_nonneg_left h₄ hC).trans_eq (pow_succ' C l).symm)
  exact hc L le_rfl

/-- An exponential moment costing exp(2L) gives an additive L+p cost in
Lp, not the much larger L*p. -/
theorem condExp_energy_moment {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {S : Ω → ℝ} (hS : Measurable[mΩ] S) (hs : ∀ w, 0 ≤ S w) {M v : ℝ}
    (hcap : ∀ᵐ w ∂P, S w ≤ M) (hv : 2 ≤ v) (L : ℕ)
    (hmgf : P[fun w ↦ exp (S w/256) | m] ≤ᵐ[P] fun _ ↦ exp (2*L)) :
    P[fun w ↦ (S w)^v | m] ≤ᵐ[P] fun _ ↦ (1024*((L:ℝ)+v))^v := by
  let := mΩ
  let A := 2*(L:ℝ)+v
  let d := 256*A
  let c := exp (-(2*(L:ℝ)))
  let Y := fun w ↦ exp (S w/256)
  have hv' : 0 < v := by linarith
  have ha : 0 < A := by dsimp [A];positivity
  have hd : 0 < d := by dsimp [d];positivity
  have hc : 0 ≤ c := (exp_pos _).le
  have hbound (x : ℝ) (hx : 0 ≤ x) : x^v ≤ d^v*(1+c*exp (x/256)) := by
    by_cases h : x≤d
    · exact (rpow_le_rpow hx h hv'.le).trans (le_mul_of_one_le_right (rpow_nonneg hd.le _)
        (le_add_of_nonneg_right (mul_nonneg hc (exp_pos _).le)))
    let z := x/d
    have hzx : d*z=x := mul_div_cancel₀ _ hd.ne'
    have hz : 1 ≤ z := (one_le_div hd).mpr (le_of_not_ge h)
    have hzz : 0 < z := lt_of_lt_of_le zero_lt_one hz
    have he : z^v ≤ exp (x/256 -(2*L)) := by
      rw [rpow_def_of_pos hzz]
      apply exp_le_exp.mpr
      have hlog := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hzz) hv'.le
      have h1 : 0 ≤ 2*(L:ℝ)*(z-1) := mul_nonneg (by positivity) (by linarith)
      rw [← hzx]
      dsimp [d,A]
      linarith only [hlog,h1,hv'.le]
    rw [← hzx,mul_rpow hd.le hzz.le]
    apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hd.le _)
    rw [hzx, show c*exp (x/256) = exp (x/256-(2*L)) by dsimp [c];rw [← exp_add];congr 1;ring]
    exact he.trans (le_add_of_nonneg_left zero_le_one)
  have hi := integrable_bounded_rpow hS hs hcap hv'.le
  have hY : Integrable Y P := by
    apply (integrable_const (exp (M/256))).mono' (hS.div_const 256).exp.aestronglyMeasurable
    filter_upwards [hcap] with w hw
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (by gcongr)
  let Q := (fun _ : Ω ↦ (1:ℝ)) + c • Y
  have hQ : Integrable Q P := (integrable_const _).add (hY.smul _)
  have hdom : (fun w ↦ (S w)^v) ≤ᵐ[P] d^v • Q := Filter.Eventually.of_forall (fun w ↦ hbound _ (hs w))
  have hmono := condExp_mono (m := m) hi (hQ.smul _) hdom
  have hsum := condExp_add (m := m) (integrable_const (1:ℝ) (μ := P)) (hY.smul c)
  rw [condExp_const hm] at hsum
  filter_upwards [hmono,condExp_smul (μ := P) (d^v) Q m,hsum,condExp_smul (μ := P) c Y m,hmgf]
    with w h₁ h₂ h₃ h₄ h₅
  rw [h₂,Pi.smul_apply,smul_eq_mul] at h₁
  change P[Q | m] w = _ at h₃
  rw [h₃,Pi.add_apply,h₄,Pi.smul_apply,smul_eq_mul] at h₁
  have hh := mul_le_mul_of_nonneg_left h₅ hc
  have heq : c*exp (2*L) = 1 := by dsimp [c];rw [← exp_add];simp
  rw [heq] at hh
  have hdom' : 1+c*P[Y | m] w ≤ 2 := by linarith only [hh]
  have htwo : (2:ℝ) ≤ 2^v := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show 1≤v by linarith)
  refine h₁.trans ((mul_le_mul_of_nonneg_left (hdom'.trans htwo) (rpow_nonneg hd.le _)).trans ?_)
  rw [← mul_rpow hd.le (by norm_num : (0:ℝ) ≤ 2)]
  apply rpow_le_rpow (by positivity) _ hv'.le
  dsimp [d,A]
  linarith

end LastIterate
