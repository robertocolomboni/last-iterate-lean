module
public import LastIterate.Panel.ConeBudget
public import LastIterate.Levels.Packing

/-! The manuscript's alternative ball-packing count under the weaker
projection tolerance one half. No use of the 4d potential argument. -/
public section
namespace LastIterate.Panel
open Set Metric
open scoped RealInnerProductSpace

theorem panel_packing {m d : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (hu : ∀ i, ‖u i‖=1)
    (hp : ∀ i, ‖coneProjection (PointedCone.hull ℝ (earlierChords u i : Set _))
      (positive_hull_closed _) (u i)‖ ≤ 1/2) : m ≤ 3^d := by
  classical
  have sep {i j : Fin m} (hij : i<j) : 1 ≤ ‖u i-u j‖ := by
    have he : u i∈earlierChords u j := by
      simp only [earlierChords,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨i,hij,rfl⟩
    let C := PointedCone.hull ℝ (earlierChords u j : Set (EuclideanSpace ℝ (Fin d)))
    have hmem : u i ∈ (C:Set _) ∩ closedBall 0 1 :=
      ⟨PointedCone.subset_hull he,by simp [mem_closedBall,hu]⟩
    have hm := (cone_projection_maximum C (positive_hull_closed _) (u j)).2 (mem_image_of_mem _ hmem)
    have hi : ⟪u i,u j⟫ ≤ 1/2 := hm.trans (hp j)
    have hs := norm_sub_sq_real (u i) (u j)
    rw [hu,hu] at hs
    nlinarith only [hs,hi,norm_nonneg (u i-u j)]
  have sep' (i j : Fin m) (h : i≠j) : 1≤‖u i-u j‖ := by
    rcases lt_or_gt_of_ne h with h | h
    · exact sep h
    · rw [norm_sub_rev]; exact sep h
  have inj : Function.Injective u := by
    intro i j h; by_contra hn
    have hbad := sep' i j hn
    rw [h,sub_self,norm_zero] at hbad; norm_num at hbad
  let s := Finset.univ.image u
  have hc := separated_direction_card s (r:=1) zero_lt_one
    (by intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact (hu i).le)
    (by intro x hx y hy h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy; exact sep' i j (fun he ↦ h (congrArg u he)))
  rw [show s.card=m by simp [s,Finset.card_image_of_injective _ inj],finrank_euclideanSpace_fin] at hc
  norm_num at hc
  exact_mod_cast hc

end LastIterate.Panel
