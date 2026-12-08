module
public import LastIterate.ProximalOrbit

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
@[expose] public section
namespace LastIterate.ExactProximalRun
open Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Set E} {F : E → ℝ} {W : ℕ → E} {n : ℕ} {η D : ℝ}

theorem sharp_comparator (run : ExactProximalRun H F W η n) (hη : 0<η) (hn : 0<n) {u : E} (hu : u∈H) :
    F (W n)-F u≤‖W 0-u‖^2/(4*n*η) := by
  have hen := run.terminal_step_energy hη hn hu (i:=n) le_rfl
  have hs := run.step_support hη (show n-1<n by omega) u hu
  rw [show n-1+1=n by omega,real_inner_smul_left,← div_eq_inv_mul] at hs
  have hlow : -⟪W (n-1)-W n,u-W n⟫≤‖W n-W (n-1)‖*‖W n-u‖ := by
    have hc := (neg_le_abs _).trans (abs_real_inner_le_norm (W (n-1)-W n) (u-W n))
    rwa [norm_sub_rev (W (n-1)) (W n),norm_sub_rev u (W n)] at hc
  have hmid := (div_le_iff₀ hη).mp (show ⟪W (n-1)-W n,u-W n⟫/η≤F u-F (W n) by linarith only [hs])
  have hg : η*(F (W n)-F u)≤‖W n-W (n-1)‖*‖W n-u‖ := by linarith only [hmid,hlow]
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  apply (le_div_iff₀ (by positivity : 0<4*(n:ℝ)*η)).mpr
  nlinarith only [hen,mul_le_mul_of_nonneg_left hg hn'.le,sq_nonneg ((n:ℝ)*‖W n-W (n-1)‖-‖W n-u‖)]

/-- A one-dimensional constrained affine objective attains equality.
The objective is finite and Lipschitz; no extended-real model is needed. -/
theorem sharp_attained {n : ℕ} (hn : 0<n) {D η : ℝ} (hD : 0<D) (hη : 0<η) :
    ∃ (F : ℝ → ℝ) (W : ℕ → ℝ),
      ExactProximalRun (Ici 0) F W η n ∧ IsMinOn F (Ici 0) 0 ∧
      W 0=D ∧ (∀ x y,|F x-F y|=(D/(2*n*η))*|x-y|) ∧
      F (W n)-F 0=D^2/(4*n*η) := by
  let a := D/(2*n*η)
  let F (x : ℝ) := a*x
  let W (t : ℕ) := D-t*(η*a)
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ha : 0<a := div_pos hD (by positivity)
  have he : (n:ℝ)*(η*a)=D/2 := by dsimp [a];field_simp
  have hnext t : W (t+1)=W t-η*a := by simp [W,Nat.cast_succ];ring
  have hF : ConvexOn ℝ (Ici 0) F := by
    refine ⟨convex_Ici _,?_⟩
    intro x _ y _ r s _ _ _
    change a*(r*x+s*y)≤r*(a*x)+s*(a*y)
    exact le_of_eq (by ring)
  refine ⟨F,W,⟨hF,?_,?_⟩,isMinOn_iff.mpr (fun v hv ↦ by change a*0≤a*v;simpa using mul_nonneg ha.le hv),?_,?_,?_⟩
  · intro t ht
    have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (t:ℝ)≤n) (mul_pos hη ha).le
    change 0≤D-t*(η*a)
    linarith only [hm,he,hD]
  · intro t _
    apply isMinOn_iff.mpr
    intro v _
    change a*W (t+1)+‖W (t+1)-W t‖^2/(2*η)≤a*v+‖v-W t‖^2/(2*η)
    rw [hnext]
    simp only [Real.norm_eq_abs,sq_abs]
    field_simp
    nlinarith only [sq_nonneg (v-(W t-η*a))]
  · simp [W]
  · intro x y
    simp [F,← mul_sub,abs_mul,abs_of_pos ha,a]
  · change a*(D-(n:ℝ)*(η*a))-a*0=_
    rw [he];dsimp [a];ring

end LastIterate.ExactProximalRun
