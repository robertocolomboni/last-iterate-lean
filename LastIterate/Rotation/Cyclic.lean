module

public import LastIterate.Rotation.Interval
import Mathlib.Tactic.Linarith

/-! # Cyclic comparison for scalar proximal steps, eq. scalar-cyclic-loss -/
public section
namespace LastIterate.Rotation
open Set Finset
open scoped BigOperators

theorem affine_exactProx {H : Set ℝ} {f g : ℝ → ℝ} {l r : ℝ} (hlr : l≤r)
    (hJ : Icc l r⊆H) {K : NNReal} (hg : ∀ x, g x=f (clip l r x)+K*dist x (clip l r x))
    {x p η : ℝ} (hη : 0<η) (hx : x∈Icc l r) (hp : p∈Icc l r)
    (he : IsExactProx H f η x p) : IsExactProx univ g η x p := by
  have hgp : g p=f p := by simp [hg p,clip_eq_self hp]
  refine ⟨Set.mem_univ _,isMinOn_iff.mpr (fun y _ ↦ ?_)⟩
  let q := clip l r y
  have hq : q∈Icc l r := clip_mem hlr y
  have hmin := isMinOn_iff.mp he.2 q (hJ hq)
  have hd := clip_dist hlr y hx
  change dist y x=dist y q+dist q x at hd
  have hn : ‖q-x‖ ≤ ‖y-x‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    linarith only [hd, dist_nonneg (x := y) (y := q)]
  have hf : f q ≤ g y := by rw [hg]; exact le_add_of_nonneg_right (mul_nonneg K.coe_nonneg dist_nonneg)
  rw [hgp]
  exact hmin.trans (add_le_add hf (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity)))

/-- The deterministic lemma applies to any nonempty closed interval,
including half-lines, the whole line, and singletons. The proximal maps
are the canonical constrained argmins; Pᵢ is applied last. -/
theorem scalar_cyclic_loss {n : ℕ} [NeZero n] {H : Set ℝ} {f : Fin n → ℝ → ℝ}
    (o : ∀ i, ProxObjective H (f i)) {η w u : ℝ} (hη : 0<η) (hw : w∈H) (hu : u∈H) :
    (∑ i, (f i (backward (fun j ↦ (o j).prox η hη) i n w)-f i u))/n ≤ |w-u|^2/(2*n*η) := by
  let P i := (o i).prox η hη
  have hH := (o 0).convex.1
  obtain ⟨l,r,hlr,hJ,huJ,hwJ,hpath⟩ := trajectory_interval hH hw hu
    (P := P) (fun i x ↦ ((o i).prox_spec hη x).1)
  rcases eq_or_lt_of_le hlr with rfl | hlr
  · have hu' : u=l := huJ.2.antisymm huJ.1
    have hw' : w=l := hwJ.2.antisymm hwJ.1
    have hr i : backward P i n w=l := (hpath i n le_rfl).2.antisymm (hpath i n le_rfl).1
    change (∑ i, (f i (backward P i n w)-f i u))/n ≤ _
    simp_rw [hr]
    simp [hu',hw']
  have hext (i : Fin n) : ∃ (g : ℝ → ℝ) (K : NNReal), ProxObjective Set.univ g ∧ ∀ x,
      g x=f i (clip l r x)+K*dist x (clip l r x) := by
    obtain ⟨L,hL⟩ := (o i).lipschitz
    exact affine_continuation hlr.le ((o i).convex.subset hJ (convex_Icc l r)) (hL.mono hJ)
  choose g K og he using hext
  have agree (i : Fin n) {v : ℝ} (hv : v∈Icc l r) : g i v=f i v := by
    simp [he i v,clip_eq_self hv]
  let Q i := (og i).prox η hη
  have hsame (i : Fin n) (k : ℕ) (hk : k≤n) : backward Q i k w=backward P i k w := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      simp only [backward,ih (i+1) (by omega : k≤n)]
      let v := backward P (i+1) k w
      have hp : P i v∈Icc l r := hpath i (k+1) hk
      exact ((og i).prox_spec hη v).unique
        (affine_exactProx hlr.le hJ (he i) hη (hpath (i+1) k (by omega)) hp ((o i).prox_spec hη v))
        hη (og i).convex
  have h := cyclic_line og hη w u
  change (∑ i, (g i (backward Q i n w)-g i u))/n ≤ _ at h
  simp_rw [fun i ↦ hsame i n le_rfl, fun i ↦ agree i (hpath i n le_rfl),fun i ↦ agree i huJ] at h
  simpa only [sq_abs] using h

end LastIterate.Rotation
