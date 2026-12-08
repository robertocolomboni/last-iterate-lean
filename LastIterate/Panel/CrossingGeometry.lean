module
public import LastIterate.Panel.ChordScore
public import LastIterate.Panel.CommitLists
public import LastIterate.Panel.ConeBudget

/-! How retained comparison points yield the successive cone directions
used to rule out 6d successful crossings. -/
public section
namespace LastIterate.Panel.Commit
open Set Metric NormedSpace
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

omit [FiniteDimensional ℝ E] in
theorem normalized_projection_bound (C : PointedCone ℝ E) (hc : IsClosed (C:Set E))
    (w : E) {η : ℝ} (hh : ‖coneProjection C hc w‖ ≤ η) :
    ‖coneProjection C hc (normalize w)‖ ≤ ‖w‖⁻¹*η := by
  obtain ⟨p,hp,he⟩ := (cone_projection_maximum C hc (normalize w)).1
  obtain h := ((cone_projection_maximum C hc w).2 (mem_image_of_mem _ hp)).trans hh
  change ⟪p,normalize w⟫ = _ at he
  change ⟪p,w⟫ ≤ η at h
  rw [← he,NormedSpace.normalize,real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))

/-- The panel comparison quantifies over every earlier-hull point y and
then chooses a retained candidate. Minimax gives ONE new representative
that works against all earlier chords at once. -/
theorem terminal_representative (x : E) (U S : Finset E) (hS : S.Nonempty)
    {η L : ℝ} (hη : 0<η) (hL : 0<L)
    (hsep : ∀ w∈convexHull ℝ (S:Set E), η*L/2 ≤ ‖x-w‖)
    (hpanel : ∀ y∈convexHull ℝ (U:Set E), ∃ w∈S, ⟪x-y,x-w⟫ ≤ η*‖x-y‖) :
    ∃ w∈convexHull ℝ (S:Set E), score (convexHull ℝ (U:Set E)) x w ≤ 2/L := by
  classical
  have hn : (chords x S).Nonempty := by simpa [chords] using hS
  obtain ⟨v,hv,hp⟩ := panel_minimax (chords x U) (chords x S) hn hη.le (by
    intro p hp; rw [hull_chords] at hp; obtain ⟨y,hy,rfl⟩ := hp
    obtain ⟨w,hw,hh⟩ := hpanel y hy
    exact ⟨x-w,Finset.mem_image_of_mem _ hw,hh⟩)
  rw [hull_chords] at hv; obtain ⟨w,hw,rfl⟩ := hv
  refine ⟨w,hw,?_⟩
  rw [score_projection]
  apply (normalized_projection_bound _ _ _ hp).trans
  have hnorm : 0<‖x-w‖ := (by positivity : 0<η*L/2).trans_le (hsep w hw)
  rw [← div_eq_inv_mul]
  exact (div_le_div_iff₀ hnorm hL).mpr (by linarith only [hsep w hw])

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Use the true low-risk condition to derive, rather than posit, the
terminal separation of every candidate-hull point. -/
theorem terminal_risk_separation {H : Set E} {F : E → ℝ} (hF : ConvexOn ℝ H F)
    (hlip : LipschitzOnWith 1 F H) (x : E) (hx : x∈H) (S : Finset E)
    {Fstar η L h : ℝ} (hη : 0<η) (hcost : ∀ w∈S, w∈H ∧ F w≤Fstar+η*(3*L+2+h/8))
    (hterminal : Fstar+η*(4*L)<F x) (hroom : 2+h/8≤L/2) :
    ∀ w∈convexHull ℝ (S:Set E), η*L/2 ≤ ‖x-w‖ := by
  have hsub := convexHull_min (t:={w∈H | F w≤Fstar+η*(3*L+2+h/8)}) hcost (hF.convex_le _)
  intro w hw
  obtain ⟨hwH,hwF⟩ := hsub hw
  have hm := hlip.dist_le_mul x hx w hwH
  rw [Real.dist_eq,dist_eq_norm] at hm
  have hdiff : F x-F w ≤ ‖x-w‖ := (le_abs_self _).trans (by simpa using hm)
  nlinarith only [hdiff,hterminal,hwF,mul_le_mul_of_nonneg_left hroom hη.le]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem earlier_unit_chords {m : ℕ} (x : E) (w : Fin m → E) (i : Fin m) :
    PointedCone.hull ℝ (earlierChords (fun j ↦ normalize (x-w j)) i:Set E) =
    PointedCone.hull ℝ (chords x (earlierChords w i):Set E) := by
  rw [← normalized_cone (chords x (earlierChords w i))]
  congr 1
  simp [earlierChords,chords,Set.image_image]

theorem count_committed {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w : Fin m → EuclideanSpace ℝ (Fin d))
    (hfar : ∀ i, x ≠ w i)
    (hscore : ∀ i, score (convexHull ℝ (earlierChords w i:Set _)) x (w i) ≤ 1/(4*Real.sqrt d)) :
    m≤4*d := by
  let v (i : Fin m) := normalize (x-w i)
  apply panel_budget_finite v (fun i ↦ norm_normalize (sub_ne_zero.mpr (hfar i)))
  intro i
  have hp := hscore i
  rw [score_projection] at hp
  have he := earlier_unit_chords x w i
  change PointedCone.hull ℝ (earlierChords v i:Set (EuclideanSpace ℝ (Fin d))) = _ at he
  convert hp using 1
  congr 2

/-- At the cutoff the protocol tests 6d levels. Each representative may
lose up to e relative to its hull's terminal optimum; this also permits
the last point to be a true optimizer (zero loss). -/
theorem impossible_six_levels {d : ℕ} (hd : 0<d) {η L e : ℝ} (hη : 0<η) (hL : 0<L)
    (hroom : 2/L+e ≤ 1/(4*Real.sqrt d))
    (x : EuclideanSpace ℝ (Fin d)) (S : Fin (6*d) → Finset (EuclideanSpace ℝ (Fin d)))
    (w : Fin (6*d) → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, w i∈convexHull ℝ (S i : Set _))
    (hn : ∀ i, (S i).Nonempty)
    (hfar : ∀ i p, p∈convexHull ℝ (S i:Set _) → η*L/2 ≤ ‖x-p‖)
    (hpanel : ∀ i y, y∈convexHull ℝ (earlierChords w i:Set _) →
      ∃ v∈S i, ⟪x-y,x-v⟫ ≤ η*‖x-y‖)
    (hnear : ∀ i, score (convexHull ℝ (earlierChords w i:Set _)) x (w i) ≤
      sInf (score (convexHull ℝ (earlierChords w i:Set _)) x '' convexHull ℝ (S i:Set _))+e) :
    False := by
  have hcount := count_committed x w (fun i ↦ sub_ne_zero.mp <| norm_pos_iff.mp
    ((by positivity : 0<η*L/2).trans_le (hfar i _ (hw i)))) (fun i ↦ ?_)
  · omega
  · obtain ⟨v,hv,hbest⟩ := terminal_representative x (earlierChords w i) (S i) (hn i) hη hL
      (hfar i) (hpanel i)
    let U := convexHull ℝ (earlierChords w i:Set (EuclideanSpace ℝ (Fin d)))
    have hb : BddBelow (score U x '' convexHull ℝ (S i:Set _)) := by
      refine ⟨0,?_⟩; rintro _ ⟨y,_,rfl⟩
      rcases U.eq_empty_or_nonempty with h | ⟨a,ha⟩
      · simp [score,h]
      · exact (angle_nonneg x y a).trans (le_csSup (bounded_angles U x y) (mem_image_of_mem _ ha))
    exact (hnear i).trans ((add_le_add ((csInf_le hb (mem_image_of_mem _ hv)).trans hbest) (le_refl e)).trans hroom)

end LastIterate.Panel.Commit
