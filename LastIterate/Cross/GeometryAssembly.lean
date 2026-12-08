module

public import LastIterate.Cross.TerminalGeometry

/-! Apply the six-level cone argument to the actual finite row ranges.
Only nonterminal representatives are committed; the last one is replaced
by an exact optimizer at the terminal point. -/

public section
namespace LastIterate.Cross
open Set Real MeasureTheory Panel Panel.Commit
open scoped RealInnerProductSpace

theorem earlier_as_range {E : Type*} {m : ℕ} (w : Fin m → E) (i : Fin m) :
    (earlierChords w i : Set E)=range (fun j : Fin i.val ↦ w ⟨j.val,j.2.trans i.2⟩) := by
  classical
  ext a
  simp only [earlierChords,Finset.mem_coe,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j.val,hj⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨⟨j.val,j.2.trans i.2⟩,j.2,rfl⟩

theorem impossible_retained_lists {d r : ℕ} (hd : 0<d) {H : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ConvexOn ℝ H F) (hlip : LipschitzOnWith 1 F H)
    {Fstar η h L e : ℝ} (hη : 0<η) (hL : 0<L) (he : 0≤e) (room : 2/L+e≤1/(4*sqrt d))
    (hsep : 2+h/8≤L/2) (x : EuclideanSpace ℝ (Fin d)) (hx : x∈H) (hxF : Fstar+η*(4*L)<F x)
    (R : Fin (6*d) → Fin (r+1) → EuclideanSpace ℝ (Fin d)) (rep : ℕ → EuclideanSpace ℝ (Fin d))
    (low : ∀ i b,R i b∈H ∧ F (R i b)≤Fstar+η*(3*L+2+h/8))
    (hrep : ∀ i : Fin (6*d), rep i.val ∈ convexHull ℝ (range (R i)))
    (hpanel : ∀ (i : Fin (6*d)) y, y∈convexHull ℝ (range (fun k : Fin i.val ↦ rep k.val)) →
      ∃ b, ⟪x-y,x-R i b⟫ ≤η*‖x-y‖)
    (hnear : ∀ (i : Fin (6*d)), i.val+1<6*d →
      let U := convexHull ℝ (range (fun k : Fin i.val ↦ rep k.val))
      score U x (rep i.val)≤sInf (score U x '' convexHull ℝ (range (R i)))+e) :
    False := by
  classical
  let : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
  let : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩
  let S := fun i ↦ Finset.univ.image (R i)
  have hS i : (S i : Set _) = range (R i) := by simp [S]
  have hlow : Fstar+η*(3*L+2+h/8)<F x := by
    have h := mul_le_mul_of_nonneg_left hsep hη.le
    nlinarith only [h,hxF,mul_pos hη hL]
  have hfill i : ∀ y∈convexHull ℝ (range (R i)),y∈H ∧ F y≤Fstar+η*(3*L+2+h/8) :=
    risk_hull (U := range (R i)) hF (fun _ ⟨b,hb⟩ ↦ hb ▸ low i b)
  let last : Fin (6*d) := ⟨6*d-1,by omega⟩
  let U := fun j : Fin last.val ↦ rep j.val
  have hUlow (j : Fin last.val) : U j∈H ∧ F (U j)≤Fstar+η*(3*L+2+h/8) :=
    hfill (⟨j.val,j.2.trans last.2⟩ : Fin (6*d)) _ (hrep _)
  have hr₀ : x∉convexHull ℝ (range (R last)) := fun hh ↦ (not_le_of_gt hlow) (hfill _ _ hh).2
  have hu₀ : x∉convexHull ℝ (range U) := fun hh ↦ (not_le_of_gt hlow)
    (risk_hull (U := range U) hF (fun _ ⟨j,hj⟩ ↦ hj ▸ hUlow j) _ hh).2
  obtain ⟨y,hy,hymin⟩ := exists_terminal_minimizer x (R last) U hr₀ hu₀
  let w := fun i : Fin (6*d) ↦ if i=last then y else rep i.val
  have hw i : w i∈convexHull ℝ (S i : Set _) := by
    rw [hS];by_cases he : i=last
    · subst i;simpa [w] using hy
    · simpa [w,he] using hrep i
  have hprior (i : Fin (6*d)) : (earlierChords w i:Set _)=range (fun j : Fin i.val ↦ rep j.val) := by
    rw [earlier_as_range]
    congr 1
    funext j
    have hn : (⟨j.val,j.2.trans i.2⟩ : Fin (6*d))≠last := by
      intro heq
      have hval := congrArg Fin.val heq
      change j.val=6*d-1 at hval
      omega
    simp [w,hn]
  apply impossible_six_levels hd hη hL room x S w hw
  · intro i
    exact ⟨R i 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  · intro i
    exact terminal_risk_separation hF hlip x hx (S i) hη
      (fun a ha ↦ by rw [← Finset.mem_coe,hS] at ha;obtain ⟨b,rfl⟩ := ha;exact low i b) hxF hsep
  · intro i a ha
    rw [hprior] at ha
    obtain ⟨b,hb⟩ := hpanel i a ha
    exact ⟨R i b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,hb⟩
  · intro i
    rw [hprior,hS]
    by_cases hi : i=last
    · subst i
      simp only [w,↓reduceIte]
      exact hymin.le.trans (le_add_of_nonneg_right he)
    · have hlt : i.val+1<6*d := by
        by_contra! h
        exact hi (Fin.ext (by change i.val=6*d-1;omega))
      simpa [w,hi] using hnear i hlt

/-- Before applying the terminal cone contradiction, derive the
near-optimality of EVERY earlier chosen point from its actual forecast
certificate, not from a hypothesis about terminal angular errors. -/
theorem impossible_committed_rows {d r : ℕ} (hd : 0<d) {H : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ConvexOn ℝ H F) (hlip : LipschitzOnWith 1 F H)
    {Fstar η h L B v : ℝ} (hη : 0<η) (hL : 0<L) (hh : 0<h) (hB : 1≤B) (hsize : 8*B^2≤h)
    (room : 2/L+16*B^2/h≤1/(4*sqrt d)) (hsep : 2+h/8≤L/2) (hvar : 2+v+h/8≤h/2)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x∈H) (hxF : Fstar+η*(4*L)<F x)
    (R : Fin (6*d) → Fin (r+1) → EuclideanSpace ℝ (Fin d)) (rep : ℕ → EuclideanSpace ℝ (Fin d))
    (level : Fin (6*d) → ℝ) (hlvl : ∀ i,level i≤3*L) (hgap : ∀ i j,i<j → level i+h≤level j)
    (low : ∀ i b,R i b∈H ∧ F (R i b)≤Fstar+η*(level i+2+h/8))
    (q : Fin (6*d) → EuclideanSpace ℝ (Fin d)) (J : Fin (6*d) → ℕ)
    (hq : ∀ i,q i∈H ∧ 0<J i ∧ level i-v≤(F (q i)-Fstar)/η ∧
      supportSlope H F (q i)≤B/sqrt (J i) ∧ ‖x-q i‖≤B*η*sqrt (J i))
    (hrep : ∀ i : Fin (6*d),rep i.val∈convexHull ℝ (range (R i)))
    (hcert : ∀ (i : Fin (6*d)) (hi : i.val+1<6*d),
      Certifies H F (q ⟨i.val+1,hi⟩,R i,fun k : Fin i.val ↦ rep k.val) (rep i.val))
    (hpanel : ∀ (i : Fin (6*d)) y,y∈convexHull ℝ (range (fun k : Fin i.val ↦ rep k.val)) →
      ∃ b, ⟪x-y,x-R i b⟫≤η*‖x-y‖) : False := by
  have hbase i : ∀ y∈convexHull ℝ (range (R i)),y∈H ∧ F y≤Fstar+η*(level i+2+h/8) :=
    risk_hull (U := range (R i)) hF (fun _ ⟨b,he⟩ ↦ he ▸ low i b)
  apply impossible_retained_lists hd hF hlip hη hL (by positivity) room hsep x hx hxF R rep
    (fun i b ↦ ⟨(low i b).1,(low i b).2.trans (by have h := mul_le_mul_of_nonneg_left (hlvl i) hη.le;linarith only [h])⟩)
    hrep hpanel
  intro i hi
  let j : Fin (6*d) := ⟨i.val+1,hi⟩
  let U := fun k : Fin i.val ↦ rep k.val
  have hold (k : Fin i.val) : U k∈H ∧ F (U k)≤Fstar+η*(level i+2+h/8) := by
    let l : Fin (6*d) := ⟨k.val,k.2.trans i.2⟩
    have h₁ := hbase l _ (hrep l)
    have h₂ := hgap l i k.2
    refine ⟨h₁.1,h₁.2.trans ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hη.le,mul_pos hη hh]
  have hc := hcert i hi
  have ha := hq j
  exact hc.2.2 x (J j) B h η ha.2.1 hη hB hsize ha.1 (fun b ↦ (low i b).1) (fun k ↦ (hold k).1)
    ha.2.2.2.1 ha.2.2.2.2 (older_hull_risk hF hη (hgap i j (Nat.lt_succ_self _)) hvar ha.2.2.1
      (R i) U (low i) hold)

end LastIterate.Cross
