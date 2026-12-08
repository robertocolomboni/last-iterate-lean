module

public import LastIterate.Rotation.Approximation
public import LastIterate.Panel.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compact interval reduction and affine continuation of the losses -/
public section
namespace LastIterate.Rotation
open Set
open scoped BigOperators

@[expose] def clip (l r x : ℝ) := max l (min r x)

theorem clip_mem {l r : ℝ} (hlr : l≤r) (x : ℝ) : clip l r x ∈ Icc l r :=
  ⟨le_max_left ..,max_le hlr (min_le_left ..)⟩

theorem clip_eq_self {l r x : ℝ} (hx : x∈Icc l r) : clip l r x=x := by
  simp [clip,min_eq_right hx.2,max_eq_right hx.1]

/-- Projecting a point onto a closed interval cuts its distance to each
feasible point into the exterior segment plus the remaining segment. -/
theorem clip_dist {l r : ℝ} (hlr : l≤r) (x : ℝ) {v : ℝ} (hv : v∈Icc l r) :
    dist x v = dist x (clip l r x) + dist (clip l r x) v := by
  by_cases hl : x≤l
  · have hxl : clip l r x=l := by simp [clip,min_eq_right (hl.trans hlr),max_eq_left hl]
    rw [hxl]
    simp only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hl.trans hv.1)),
      abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr hv.1)]
    ring
  · by_cases hr : r≤x
    · have hxr : clip l r x=r := by simp [clip,min_eq_left hr,max_eq_right hlr]
      rw [hxr]
      simp only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hv.2.trans hr)),
        abs_of_nonneg (sub_nonneg.mpr hr),abs_of_nonneg (sub_nonneg.mpr hv.2)]
      ring
    · simp [clip_eq_self (show x∈Icc l r from ⟨le_of_not_ge hl,le_of_not_ge hr⟩)]

/-- A convex function on a compact interval is extended by exactly the
two affine exterior slopes ±K. To see convexity without differentiability,
identify the formula with the scaled infimal Lipschitz extension. -/
theorem affine_continuation {l r : ℝ} (hlr : l≤r) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc l r) f) {L : NNReal} (hL : LipschitzOnWith L f (Icc l r)) :
    ∃ (g : ℝ → ℝ) (K : NNReal), ProxObjective univ g ∧ ∀ x,
      g x = f (clip l r x)+K*dist x (clip l r x) := by
  let J := Icc l r
  let : Nonempty J := ⟨⟨l,left_mem_Icc.mpr hlr⟩⟩
  let K := L+1
  have hk : 0 < (K:ℝ) := by dsimp [K]; positivity
  have hLK : (L:ℝ) ≤ K := by dsimp [K]; simp
  let F (x : ℝ) := (K:ℝ)⁻¹ * f x
  let h (v : J) := F v
  have hLip : LipschitzWith 1 h := by
    apply LipschitzWith.of_dist_le_mul
    intro v t
    have h' := hL.dist_le_mul _ v.2 _ t.2
    change dist ((K:ℝ)⁻¹*f v) ((K:ℝ)⁻¹*f t) ≤ _*dist (v:ℝ) t
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hk)]
    simp only [NNReal.coe_one,one_mul]
    apply (inv_mul_le_iff₀ hk).mpr
    exact h'.trans (mul_le_mul_of_nonneg_right hLK dist_nonneg)
  have hconv : ConvexOn ℝ J F := hf.smul (inv_nonneg.mpr hk.le)
  let U := Panel.extendUnit J h
  have hUc : ConvexOn ℝ univ U := Panel.extend_convex hconv hLip
  have hUl : LipschitzWith 1 U := Panel.extend_lipschitz hLip
  let g (x : ℝ) := (K:ℝ)*U x
  refine ⟨g,K,⟨Set.univ_nonempty,isClosed_univ,hUc.smul hk.le,K,?_⟩,?_⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x _ y _
    change dist ((K:ℝ)*U x) ((K:ℝ)*U y) ≤ _
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hUl.dist_le_mul x y) hk.le
  · intro x
    let p : J := ⟨clip l r x,clip_mem hlr x⟩
    have he : U x = h p + dist x (p:ℝ) := by
      refine le_antisymm (Panel.extend_le_test hLip x p) (le_ciInf ?_)
      intro v
      have hh : h p-h v ≤ dist (p:ℝ) (v:ℝ) :=
        (le_abs_self _).trans (by simpa only [Real.dist_eq,NNReal.coe_one,one_mul,
          Subtype.dist_eq] using hLip.dist_le_mul p v)
      have hd : dist x (v:ℝ) = dist x (p:ℝ) + dist (p:ℝ) (v:ℝ) := clip_dist hlr x v.2
      linarith
    dsimp [g]
    rw [he]
    dsimp [h,F,p]
    field_simp

/-- All partial rotated trajectories, including the length-zero start,
fit in a compact interval contained in the original feasible set. Its
endpoints are the minimum and maximum of the finite family. -/
theorem trajectory_interval {n : ℕ} [NeZero n] {H : Set ℝ} (hH : Convex ℝ H)
    {w u : ℝ} (hw : w∈H) (hu : u∈H) {P : Fin n → ℝ → ℝ} (hp : ∀ i x, P i x∈H) :
    ∃ l r, l≤r ∧ Icc l r⊆H ∧ u∈Icc l r ∧ w∈Icc l r ∧
      ∀ i k, k≤n → backward P i k w∈Icc l r := by
  classical
  let T := (Finset.univ : Finset (Fin n × Fin (n+1))).image (fun j ↦ backward P j.1 j.2.val w)
  let A := insert u (insert w T)
  have hne : A.Nonempty := ⟨u,Finset.mem_insert_self ..⟩
  have hmem (i : Fin n) (k : ℕ) (hk : k≤n) : backward P i k w ∈ A := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(i,⟨k,by omega⟩),Finset.mem_univ _,rfl⟩
  have hsub : ∀ x∈A,x∈H := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hw
    obtain ⟨⟨i,j⟩,-,rfl⟩ := Finset.mem_image.mp hx
    cases j.val with
    | zero => exact hw
    | succ k => exact hp i _
  have hm (x : ℝ) (hx : x∈A) : x∈Icc (A.min' hne) (A.max' hne) :=
    ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩
  have huA := hm u (Finset.mem_insert_self ..)
  exact ⟨_,_,huA.1.trans huA.2,
    hH.ordConnected.out (hsub _ (Finset.min'_mem _ _)) (hsub _ (Finset.max'_mem _ _)),
    hm u (Finset.mem_insert_self ..),hm w (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)),
    fun i k hk ↦ hm _ (hmem i k hk)⟩

end LastIterate.Rotation
