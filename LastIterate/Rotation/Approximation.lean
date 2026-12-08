module

public import LastIterate.Rotation.Envelope
public import LastIterate.Rotation.Smooth
import Mathlib.Tactic.Linarith

/-! # From smooth cycles to the original Lipschitz losses on the line -/
public section
namespace LastIterate.Rotation
open Set Filter Refinement Finset
open scoped Topology BigOperators
variable {f : ℝ → ℝ}

theorem regular_prox_exists (o : ProxObjective univ f) {a η : ℝ} (ha : 0<a) (hη : 0<η) (x : ℝ) :
    ∃ q, IsExactProx univ (regular o a ha) η x q := by
  apply exists_exactProx_of_lower_cone (A := moreau o a ha x) (G := |gradient o a ha x|)
    hη Set.univ_nonempty isClosed_univ
    ((show Continuous (regular o a ha) from continuous_iff_continuousAt.mpr
      (fun y ↦ (regular_deriv o ha y).continuousAt)).continuousOn.lowerSemicontinuousOn)
  intro y _
  have h₁ := (envelope_quadratic o ha x y).1
  have h₂ := neg_abs_le ((y-x)*gradient o a ha x)
  rw [abs_mul] at h₂
  rw [regular,Real.norm_eq_abs]
  nlinarith only [h₁,h₂,mul_nonneg ha.le (sq_nonneg y)]

@[expose] noncomputable def regularProx (o : ProxObjective univ f) (a η : ℝ)
    (ha : 0<a) (hη : 0<η) (x : ℝ) := (regular_prox_exists o ha hη x).choose

theorem regularProx_spec (o : ProxObjective univ f) {a η : ℝ} (ha : 0<a) (hη : 0<η) (x : ℝ) :
    IsExactProx univ (regular o a ha) η x (regularProx o a η ha hη x) :=
  (regular_prox_exists o ha hη x).choose_spec

theorem regularProx_lip (o : ProxObjective univ f) {a η : ℝ} (ha : 0<a) (hη : 0<η) :
    LipschitzWith 1 (regularProx o a η ha hη) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := regularProx_spec o ha hη x
  have hy := regularProx_spec o ha hη y
  have h := prox_support_contraction hη hx.1 hy.1
    (hx.support hη (regular_convex o ha)) (hy.support hη (regular_convex o ha))
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using h

/-- The comparison of true and regularized proximal points in the
source, with the exact ε/2 constant. -/
theorem regularProx_error (o : ProxObjective univ f) {L : NNReal}
    (hL : LipschitzOnWith L f univ) {a η : ℝ} (ha : 0<a) (hη : 0<η) (x : ℝ) :
    (regularProx o a η ha hη x - o.prox η hη x)^2/(2*η) ≤
      a/2*(L^2+(o.prox η hη x)^2) := by
  let p := o.prox η hη x
  let q := regularProx o a η ha hη x
  have h₁ := proximal_three_point hη (o.prox_spec hη x).1 (mem_univ q) o.convex (o.prox_spec hη x).2
  have h₂ := isMinOn_iff.mp (regularProx_spec o ha hη x).2 p (mem_univ _)
  have h₃ := (envelope_error o hL ha p).1
  have h₄ := (envelope_error o hL ha q).2
  change 2*η*(f p-f q) ≤ ‖x-q‖^2-‖p-q‖^2-‖p-x‖^2 at h₁
  change regular o a ha q+‖q-x‖^2/(2*η)≤regular o a ha p+‖p-x‖^2/(2*η) at h₂
  simp only [regular,Real.norm_eq_abs,sq_abs] at h₁ h₂
  change (q-p)^2/(2*η) ≤ a/2*(L^2+p^2)
  field_simp at h₂ ⊢
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ hη.le,
    mul_le_mul_of_nonneg_right h₄ hη.le,mul_nonneg (mul_nonneg ha.le hη.le) (sq_nonneg q)]

@[expose] noncomputable def smoothTime (k : ℕ) : ℝ := 1/(k+1:ℝ)
theorem smoothTime_pos (k : ℕ) : 0<smoothTime k := by unfold smoothTime; positivity
theorem smoothTime_tendsto : Tendsto smoothTime atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem regularProx_tendsto (o : ProxObjective univ f) {η : ℝ} (hη : 0<η) (x : ℝ) :
    Tendsto (fun k ↦ regularProx o (smoothTime k) η (smoothTime_pos k) hη x)
      atTop (𝓝 (o.prox η hη x)) := by
  obtain ⟨L,hL⟩ := o.lipschitz
  let p := o.prox η hη x
  let K := η*((L:ℝ)^2+p^2)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ dist_nonneg) (g := fun k ↦ Real.sqrt (smoothTime k*K))
  · intro k
    have h := regularProx_error o hL (smoothTime_pos k) hη x
    apply Real.le_sqrt_of_sq_le
    rw [Real.dist_eq,sq_abs]
    field_simp at h
    dsimp [K,p]
    linarith only [h]
  · simpa using (smoothTime_tendsto.mul_const K).sqrt

theorem regular_loss_tendsto (o : ProxObjective univ f) {v : ℕ → ℝ} {x : ℝ}
    (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun k ↦ regular o (smoothTime k) (smoothTime_pos k) (v k)) atTop (𝓝 (f x)) := by
  obtain ⟨L,hL⟩ := o.lipschitz
  have hΔ : Tendsto (fun k ↦ f (v k)-moreau o (smoothTime k) (smoothTime_pos k) (v k))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun k ↦ (envelope_error o hL (smoothTime_pos k) _).1)
      (fun k ↦ (envelope_error o hL (smoothTime_pos k) _).2)
    simpa using (smoothTime_tendsto.mul_const ((L:ℝ)^2)).div_const 2
  have hf := (continuousOn_univ.mp hL.continuousOn).continuousAt (x := x) |>.tendsto.comp hv
  have hquad := (smoothTime_tendsto.mul (hv.pow 2)).div_const 2
  simpa [regular] using (hf.sub hΔ).add hquad

variable {n : ℕ} [NeZero n]

theorem regular_rotation_tendsto {g : Fin n → ℝ → ℝ} (o : ∀ i, ProxObjective univ (g i))
    {η : ℝ} (hη : 0<η) (i : Fin n) (k : ℕ) (w : ℝ) :
    Tendsto (fun j ↦ backward (fun i ↦ regularProx (o i) (smoothTime j) η (smoothTime_pos j) hη) i k w)
      atTop (𝓝 (backward (fun i ↦ (o i).prox η hη) i k w)) := by
  induction k generalizing i with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    let x := backward (fun i ↦ (o i).prox η hη) (i+1) k w
    let v j := backward (fun i ↦ regularProx (o i) (smoothTime j) η (smoothTime_pos j) hη) (i+1) k w
    let P j := regularProx (o i) (smoothTime j) η (smoothTime_pos j) hη
    change Tendsto (fun j ↦ P j (v j)) atTop (𝓝 ((o i).prox η hη x))
    have hlim₁ := tendsto_iff_dist_tendsto_zero.mp (ih (i+1))
    have hlim₂ := tendsto_iff_dist_tendsto_zero.mp (regularProx_tendsto (o i) hη x)
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun j ↦ dist_nonneg)
      (g := fun j ↦ dist (v j) x + dist (P j x) ((o i).prox η hη x))
    · intro j
      apply (dist_triangle _ (P j x) _).trans
      apply add_le_add_left
      simpa [P] using (regularProx_lip (o i) (smoothTime_pos j) hη).dist_le_mul (v j) x
    · simpa using hlim₁.add hlim₂

/-- Deterministic cyclic comparison on the whole line, now for the
original possibly nonsmooth objectives and their actual proximal maps. -/
theorem cyclic_line {g : Fin n → ℝ → ℝ} (o : ∀ i, ProxObjective univ (g i))
    {η : ℝ} (hη : 0<η) (w u : ℝ) :
    (∑ i, (g i (backward (fun j ↦ (o j).prox η hη) i n w)-g i u))/n ≤ (w-u)^2/(2*n*η) := by
  let P k i := regularProx (o i) (smoothTime k) η (smoothTime_pos k) hη
  let F k i := regular (o i) (smoothTime k) (smoothTime_pos k)
  have hbound k := smooth_cyclic hη (smoothTime_pos k)
    (fun i ↦ regularGrad_cont (o i) (smoothTime_pos k)) (fun i ↦ regular_deriv (o i) (smoothTime_pos k))
    (fun i _ _ h ↦ regularGrad_strong (o i) (smoothTime_pos k) h)
    (fun i ↦ regularProx_spec (o i) (smoothTime_pos k) hη) w u
  have ht (i : Fin n) : Tendsto (fun k ↦ F k i (backward (P k) i n w)-F k i u) atTop
      (𝓝 (g i (backward (fun j ↦ (o j).prox η hη) i n w)-g i u)) :=
    (regular_loss_tendsto (o i) (regular_rotation_tendsto o hη i n w)).sub
      (regular_loss_tendsto (o i) (v := fun _ ↦ u) tendsto_const_nhds)
  apply le_of_tendsto ((tendsto_finsetSum univ (fun i _ ↦ ht i)).div_const (n:ℝ))
  exact Eventually.of_forall hbound

end LastIterate.Rotation
