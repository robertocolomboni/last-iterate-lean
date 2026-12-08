module
public import LastIterate.Panel.CommitChoice
public import LastIterate.Panel.Minimax

/-! Exact bridge from the angular score at the terminal center to the
projection test in the cone budget. Representatives are points, whereas
the minimax lemma and budget take vectors. -/
@[expose] public section
namespace LastIterate.Panel.Commit
open Set Metric NormedSpace
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def chords (x : E) (U : Finset E) : Finset E := by
  classical exact U.image (fun y ↦ x-y)

theorem hull_chords (x : E) (U : Finset E) : convexHull ℝ (chords x U:Set E) =
    (fun y ↦ x-y) '' convexHull ℝ (U:Set E) := by
  let f : E →ᵃ[ℝ] E := AffineMap.const ℝ E x - AffineMap.id ℝ E
  have he : (f : E → E) = fun y ↦ x-y := rfl
  simpa only [chords,Finset.coe_image,he] using (f.image_convexHull (U:Set E)).symm

theorem normalized_cone (V : Finset E) : PointedCone.hull ℝ (NormedSpace.normalize '' (V:Set E)) =
    PointedCone.hull ℝ (V:Set E) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact (PointedCone.hull ℝ (V:Set E)).smul_mem (inv_nonneg.mpr (norm_nonneg v)) (PointedCone.subset_hull hv)
  · apply Submodule.span_le.mpr
    intro v hv
    rw [← norm_smul_normalize v]
    exact (PointedCone.hull ℝ (NormedSpace.normalize '' (V:Set E))).smul_mem (norm_nonneg _)
      (PointedCone.subset_hull (mem_image_of_mem _ hv))

variable [FiniteDimensional ℝ E] [CompleteSpace E]

theorem score_projection (U : Finset E) (x w : E) :
    score (convexHull ℝ (U:Set E)) x w =
      ‖coneProjection (PointedCone.hull ℝ (chords x U:Set E)) (positive_hull_closed _) (normalize (x-w))‖ := by
  classical
  let C := PointedCone.hull ℝ (chords x U:Set E)
  let K := convexHull ℝ (U:Set E)
  let v := normalize (x-w)
  let b := ‖coneProjection C (positive_hull_closed _) v‖
  change score K x w = b
  have hm := cone_projection_maximum C (positive_hull_closed _) v
  have nonneg : 0≤score K x w := by
    rcases K.eq_empty_or_nonempty with he | ⟨a,ha⟩
    · simp [score,he]
    · exact (angle_nonneg ..).trans (le_csSup (bounded_angles K x w) (mem_image_of_mem _ ha))
  apply le_antisymm
  · rcases K.eq_empty_or_nonempty with he | hn
    · simp [score,he,b]
    apply csSup_le (hn.image _)
    rintro _ ⟨a,ha,rfl⟩
    have hv : x-a∈C := (convexHull_min PointedCone.subset_hull C.convex)
      ((hull_chords x U).symm ▸ (mem_image_of_mem (fun y ↦ x-y) ha))
    have hl : normalize (x-a) ∈ (C:Set E) ∩ closedBall 0 1 :=
      ⟨C.smul_mem (inv_nonneg.mpr (norm_nonneg _)) hv,by simpa [mem_closedBall] using norm_unit_le (x-a)⟩
    exact max_le (norm_nonneg _) ((real_inner_comm ..).le.trans (hm.2 (mem_image_of_mem _ hl)))
  · obtain ⟨p,⟨hp,hpball⟩,he⟩ := hm.1
    change ⟪p,v⟫=b at he
    by_cases hz : p=0
    · simpa [← he,hz] using nonneg
    obtain ⟨t,ht,y,hy,hty⟩ := scale_to_convex_hull hp hz
    rw [hull_chords] at hy
    obtain ⟨a,ha,rfl⟩ := hy
    have hpdir : normalize p = normalize (x-a) := by rw [← hty,normalize_smul_of_pos ht]
    have hpbound : ‖p‖≤1 := by simpa [mem_closedBall] using hpball
    have hdot : ⟪normalize p,v⟫ ≤ score K x w := by
      rw [hpdir,real_inner_comm]
      exact (le_max_right 0 _).trans (le_csSup (bounded_angles K x w) (mem_image_of_mem _ ha))
    calc b = ⟪‖p‖ • normalize p,v⟫ := by rw [norm_smul_normalize,he]
         _ ≤ ‖p‖ * score K x w := by rw [real_inner_smul_left]; gcongr
         _ ≤ score K x w := mul_le_of_le_one_left nonneg hpbound

end LastIterate.Panel.Commit
