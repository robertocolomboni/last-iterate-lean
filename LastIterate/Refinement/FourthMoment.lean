module
public import LastIterate.Refinement.FourthStep
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence. -/
public section
namespace LastIterate.Refinement
open Set MeasureTheory ProbabilityTheory Filter Real Finset
open scoped BigOperators RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem block_fourth {K : Filtration ℕ mΩ} {n a k s : ℕ} (hs : s≤a) (hn : a+k≤n)
    (g : ℕ → Ω → Euc d) (hm : ∀ t<n,Measurable[K (t+1)] (g t))
    (hcap : ∀ t<n,∀ᵐ w ∂P,‖g t w‖≤2) (hzero : ∀ t<n,P[g t | K t] =ᵐ[P] 0) :
    ∀ᵐ w ∂P,P[fun u ↦ ‖blockSum g a k u‖^2 | K s] w ≤ 4*k ∧
      P[fun u ↦ ‖blockSum g a k u‖^4 | K s] w ≤ 80*(k:ℝ)^2 := by
  let S := blockSum g a
  let T (j p : ℕ) (w : Ω) := ‖S j w‖^p
  have hsi j (hj : a+j≤n) (p : ℕ) : Integrable (T j p) P := by
    have hme := ((blockSum_adapted g hj hm).mono (K.le _) le_rfl).norm.pow_const p
    apply (integrable_const ((2*(j:ℝ))^p)).mono' hme.aestronglyMeasurable
    filter_upwards [blockSum_bound g hj hcap] with w hw
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hw p
  change ∀ᵐ w ∂P,P[T k 2 | K s] w≤4*k ∧ P[T k 4 | K s] w≤80*(k:ℝ)^2
  induction k with
  | zero =>
    have h2 : T 0 2=0 := by ext w; simp [S,T]
    have h4 : T 0 4=0 := by ext w; simp [S,T]
    simp [h2,h4]
  | succ j ih =>
    have hj : a+j<n := by omega
    have hj' : a+(j+1)≤n := hn
    let v := g (a+j)
    let U₂ (w : Ω) := (2:ℝ) • S j w
    let U₄ (w : Ω) := (4*‖S j w‖^2) • S j w
    have hstate : Measurable[K (a+j)] (S j) := blockSum_adapted g hj.le hm
    have hm₂ : Measurable[K (a+j)] U₂ := hstate.const_smul (2:ℝ)
    have cm : Measurable[K (a+j)] (fun _ : Ω ↦ (4:ℝ)) := measurable_const
    have hm₄ : Measurable[K (a+j)] U₄ := by
      let := K (a+j)
      exact (cm.mul (hstate.norm.pow_const (2:ℕ))).smul hstate
    have hb := blockSum_bound g hj.le hcap
    have hi₂ : MemLp U₂ 2 P := by
      apply MemLp.of_bound (hm₂.mono (K.le _) le_rfl).aestronglyMeasurable (2*(2*j))
      filter_upwards [hb] with w hw
      simpa [U₂,S,norm_smul] using mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤2)
    have hi₄ : MemLp U₄ 2 P := by
      apply MemLp.of_bound (hm₄.mono (K.le _) le_rfl).aestronglyMeasurable (4*(2*j)^2*(2*j))
      filter_upwards [hb] with w hw
      rw [show ‖U₄ w‖=(4*‖S j w‖^2)*‖S j w‖ by dsimp only [U₄]; rw [norm_smul,Real.norm_of_nonneg (by positivity)]]
      change ‖S j w‖≤2*j at hw
      gcongr
    have hvi : MemLp v 2 P := MemLp.of_bound ((hm _ hj).mono (K.le _) le_rfl).aestronglyMeasurable 2 (hcap _ hj)
    have hstep₂ : ∀ᵐ w ∂P,T (j+1) 2 w ≤ T j 2 w+0*T j 2 w+4+⟪U₂ w,v w⟫ := by
      filter_upwards [hcap _ hj] with w hh
      simpa [T,S,blockSum_succ,U₂,v] using square_update (S j w) (v w) hh
    have hstep₄ : ∀ᵐ w ∂P,T (j+1) 4 w ≤ T j 4 w+40*T j 2 w+40+⟪U₄ w,v w⟫ := by
      filter_upwards [hcap _ hj] with w hh
      simpa only [T,S,blockSum_succ,U₄,v] using quartic_update (S j w) (v w) hh
    have hst : s≤a+j := by omega
    have h₂ := charge_recursion hst (hsi j hj.le 2) (hsi _ hj' 2) (hsi j hj.le 2) hi₂ hm₂ hvi (hzero _ hj) hstep₂
    have h₄ := charge_recursion hst (hsi j hj.le 4) (hsi _ hj' 4) (hsi j hj.le 2) hi₄ hm₄ hvi (hzero _ hj) hstep₄
    filter_upwards [ih hj.le,h₂,h₄] with w hp h2 h4
    push_cast; constructor <;> nlinarith only [h2,h4,hp.1,hp.2]
end LastIterate.Refinement
