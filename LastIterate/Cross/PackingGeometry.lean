module
public import LastIterate.Cross.SuccessfulGeometry
public import LastIterate.Panel.Packing

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence. -/
public section
namespace LastIterate.PackingAlternative
open Set Metric Real MeasureTheory Signs Panel Panel.Commit Cross NormedSpace
open scoped RealInnerProductSpace

theorem packing_count {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w : Fin m → EuclideanSpace ℝ (Fin d))
    (hfar : ∀ i, x ≠ w i)
    (hscore : ∀ i, score (convexHull ℝ (earlierChords w i:Set _)) x (w i) ≤ 1/2) :
    m≤3^d := by
  let v (i : Fin m) := normalize (x-w i)
  apply panel_packing v (fun i ↦ norm_normalize (sub_ne_zero.mpr (hfar i)))
  intro i
  have hp := hscore i
  rw [score_projection] at hp
  have he := earlier_unit_chords x w i
  change PointedCone.hull ℝ (earlierChords v i:Set (EuclideanSpace ℝ (Fin d))) = _ at he
  convert hp using 1
  congr 2

theorem impossible_many_levels {d m : ℕ} (hm : 3^d<m) {η L e : ℝ} (hη : 0<η) (hL : 0<L)
    (hroom : 2/L+e ≤ 1/2)
    (x : EuclideanSpace ℝ (Fin d)) (S : Fin m → Finset (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, w i∈convexHull ℝ (S i : Set _))
    (hn : ∀ i, (S i).Nonempty)
    (hfar : ∀ i p, p∈convexHull ℝ (S i:Set _) → η*L/2 ≤ ‖x-p‖)
    (hpanel : ∀ i y, y∈convexHull ℝ (earlierChords w i:Set _) →
      ∃ v∈S i, ⟪x-y,x-v⟫ ≤ η*‖x-y‖)
    (hnear : ∀ i, score (convexHull ℝ (earlierChords w i:Set _)) x (w i) ≤
      sInf (score (convexHull ℝ (earlierChords w i:Set _)) x '' convexHull ℝ (S i:Set _))+e) :
    False := by
  have hcount := packing_count x w (fun i ↦ sub_ne_zero.mp <| norm_pos_iff.mp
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

theorem impossible_many_retained {d r m : ℕ} (hm : 3^d<m) {H : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ConvexOn ℝ H F) (hlip : LipschitzOnWith 1 F H)
    {Fstar η h L e : ℝ} (hη : 0<η) (hL : 0<L) (he : 0≤e) (room : 2/L+e≤1/2)
    (hsep : 2+h/8≤L/2) (x : EuclideanSpace ℝ (Fin d)) (hx : x∈H) (hxF : Fstar+η*(4*L)<F x)
    (R : Fin m → Fin (r+1) → EuclideanSpace ℝ (Fin d)) (rep : ℕ → EuclideanSpace ℝ (Fin d))
    (low : ∀ i b,R i b∈H ∧ F (R i b)≤Fstar+η*(3*L+2+h/8))
    (hrep : ∀ i : Fin m, rep i.val ∈ convexHull ℝ (range (R i)))
    (hpanel : ∀ (i : Fin m) y, y∈convexHull ℝ (range (fun k : Fin i.val ↦ rep k.val)) →
      ∃ b, ⟪x-y,x-R i b⟫ ≤η*‖x-y‖)
    (hnear : ∀ (i : Fin m), i.val+1<m →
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
  have hmpos : 0<m := (Nat.zero_le _).trans_lt hm
  let last : Fin m := ⟨m-1,by omega⟩
  let U := fun j : Fin last.val ↦ rep j.val
  have hUlow (j : Fin last.val) : U j∈H ∧ F (U j)≤Fstar+η*(3*L+2+h/8) :=
    hfill (⟨j.val,j.2.trans last.2⟩ : Fin m) _ (hrep _)
  have hr₀ : x∉convexHull ℝ (range (R last)) := fun hh ↦ (not_le_of_gt hlow) (hfill _ _ hh).2
  have hu₀ : x∉convexHull ℝ (range U) := fun hh ↦ (not_le_of_gt hlow)
    (risk_hull (U := range U) hF (fun _ ⟨j,hj⟩ ↦ hj ▸ hUlow j) _ hh).2
  obtain ⟨y,hy,hymin⟩ := exists_terminal_minimizer x (R last) U hr₀ hu₀
  let w := fun i : Fin m ↦ if i=last then y else rep i.val
  have hw i : w i∈convexHull ℝ (S i : Set _) := by
    rw [hS];by_cases he : i=last
    · subst i;simpa [w] using hy
    · simpa [w,he] using hrep i
  have hprior (i : Fin m) : (earlierChords w i:Set _)=range (fun j : Fin i.val ↦ rep j.val) := by
    rw [earlier_as_range]
    congr 1
    funext j
    have hn : (⟨j.val,j.2.trans i.2⟩ : Fin m)≠last := by
      intro heq
      have hval := congrArg Fin.val heq
      change j.val=m-1 at hval
      omega
    simp [w,hn]
  apply impossible_many_levels hm hη hL room x S w hw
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
    · have hlt : i.val+1<m := by
        by_contra! h
        exact hi (Fin.ext (by change i.val=m-1;omega))
      simpa [w,hi] using hnear i hlt

/-- Before applying the terminal cone contradiction, derive the
near-optimality of EVERY earlier chosen point from its actual forecast
certificate, not from a hypothesis about terminal angular errors. -/
theorem impossible_many_committed {d r m : ℕ} (hm : 3^d<m) {H : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ConvexOn ℝ H F) (hlip : LipschitzOnWith 1 F H)
    {Fstar η h L B v : ℝ} (hη : 0<η) (hL : 0<L) (hh : 0<h) (hB : 1≤B) (hsize : 8*B^2≤h)
    (room : 2/L+16*B^2/h≤1/2) (hsep : 2+h/8≤L/2) (hvar : 2+v+h/8≤h/2)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x∈H) (hxF : Fstar+η*(4*L)<F x)
    (R : Fin m → Fin (r+1) → EuclideanSpace ℝ (Fin d)) (rep : ℕ → EuclideanSpace ℝ (Fin d))
    (level : Fin m → ℝ) (hlvl : ∀ i,level i≤3*L) (hgap : ∀ i j,i<j → level i+h≤level j)
    (low : ∀ i b,R i b∈H ∧ F (R i b)≤Fstar+η*(level i+2+h/8))
    (q : Fin m → EuclideanSpace ℝ (Fin d)) (J : Fin m → ℕ)
    (hq : ∀ i,q i∈H ∧ 0<J i ∧ level i-v≤(F (q i)-Fstar)/η ∧
      supportSlope H F (q i)≤B/sqrt (J i) ∧ ‖x-q i‖≤B*η*sqrt (J i))
    (hrep : ∀ i : Fin m,rep i.val∈convexHull ℝ (range (R i)))
    (hcert : ∀ (i : Fin m) (hi : i.val+1<m),
      Certifies H F (q ⟨i.val+1,hi⟩,R i,fun k : Fin i.val ↦ rep k.val) (rep i.val))
    (hpanel : ∀ (i : Fin m) y,y∈convexHull ℝ (range (fun k : Fin i.val ↦ rep k.val)) →
      ∃ b, ⟪x-y,x-R i b⟫≤η*‖x-y‖) : False := by
  have hbase i : ∀ y∈convexHull ℝ (range (R i)),y∈H ∧ F y≤Fstar+η*(level i+2+h/8) :=
    risk_hull (U := range (R i)) hF (fun _ ⟨b,he⟩ ↦ he ▸ low i b)
  apply impossible_many_retained hm hF hlip hη hL (by positivity) room hsep x hx hxF R rep
    (fun i b ↦ ⟨(low i b).1,(low i b).2.trans (by have h := mul_le_mul_of_nonneg_left (hlvl i) hη.le;linarith only [h])⟩)
    hrep hpanel
  intro i hi
  let j : Fin m := ⟨i.val+1,hi⟩
  let U := fun k : Fin i.val ↦ rep k.val
  have hold (k : Fin i.val) : U k∈H ∧ F (U k)≤Fstar+η*(level i+2+h/8) := by
    let l : Fin m := ⟨k.val,k.2.trans i.2⟩
    have h₁ := hbase l _ (hrep l)
    have h₂ := hgap l i k.2
    refine ⟨h₁.1,h₁.2.trans ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hη.le,mul_pos hη hh]
  have hc := hcert i hi
  have ha := hq j
  exact hc.2.2 x (J j) B h η ha.2.1 hη hB hsize ha.1 (fun b ↦ (low i b).1) (fun k ↦ (hold k).1)
    ha.2.2.2.1 ha.2.2.2.2 (older_hull_risk hF hη (hgap i j (Nat.lt_succ_self _)) hvar ha.2.2.1
      (R i) U (low i) hold)

theorem impossible_many_local_panels {d r m : ℕ} (hm : 3^d<m) {H : Set (RowVector d)}
    {F : RowVector d → ℝ} (hF : ConvexOn ℝ H F) (hlip : LipschitzOnWith 1 F H)
    {Fstar η h L B v C γ u : ℝ} (hη : 0<η) (hL : 0<L) (hh : 0<h) (hB : 1≤B) (hsize : 8*B^2≤h)
    (room : 2/L+16*B^2/h≤1/2) (hsep : 2+h/8≤L/2) (hvar : 2+v+h/8≤h/2)
    (hcap : C*(v+u)/γ≤h/8) (hγ : γ≤1) (hprior : 2+h/8+v+C*u≤h)
    (x : H) (hx : Fstar+η*(4*L)<F x)
    (level V : Fin m → ℝ) (hlvl : ∀ i,level i≤3*L) (hgap : ∀ i j,i<j → level i+h≤level j)
    (hV : ∀ i,V i∈Icc (level i) (level i+2))
    (R : Fin m → Fin (r+1) → RowVector d) (rep : ℕ → RowVector d)
    (q : Fin m → RowVector d) (J : Fin m → ℕ)
    (hq : ∀ i,q i∈H ∧ 0<J i ∧ level i-v≤(F (q i)-Fstar)/η ∧
      supportSlope H F (q i)≤B/sqrt (J i) ∧ ‖(x:RowVector d)-q i‖≤B*η*sqrt (J i))
    (hrep : ∀ i : Fin m,rep i.val∈convexHull ℝ (range (R i)))
    (hcert : ∀ (i : Fin m) (hi : i.val+1<m),
      Certifies H F (q ⟨i.val+1,hi⟩,R i,fun k : Fin i.val ↦ rep k.val) (rep i.val))
    (K : Fin m → Fin (r+1) → ℕ) (a : Fin m → Fin (r+1) → H) (w : (i : Fin m) → Fin i.val → H)
    (hw : ∀ i j,(w i j:RowVector d)=rep j.val)
    (hloc : ∀ i,LocalConclusions F η γ C v u (Fstar+η*V i) x (K i) (w i) (a i))
    (hrow : ∀ i,(∃ b,F (a i b)≤Fstar+η*V i+η*(h/8)) →
      range (R i)={y | ∃ b,F (a i b)≤Fstar+η*V i+η*(h/8) ∧ (a i b:RowVector d)=y}) : False := by
  have heq i := hrow i (local_exists_candidate hη hγ hcap (hloc i))
  have hlow i b : R i b∈H ∧ F (R i b)≤Fstar+η*(level i+2+h/8) := by
    have hR := mem_range_self (f := R i) b
    rw [heq] at hR
    obtain ⟨j,hf,he⟩ := hR
    rw [← he]
    exact ⟨(a i j).2,hf.trans (by
      have hmax := mul_le_mul_of_nonneg_left (hV i).2 hη.le
      linarith only [hmax])⟩
  apply impossible_many_committed hm hF hlip hη hL hh hB hsize room hsep hvar x x.2 hx R rep level hlvl hgap hlow q J hq hrep hcert
  intro i y hy
  have hold (k : Fin i.val) : F (w i k)≤Fstar+η*V i-η*(v+C*u) := by
    let j : Fin m := ⟨k.val,k.2.trans i.2⟩
    have hR := risk_hull (U := range (R j)) hF (fun _ ⟨b,he⟩ ↦ he ▸ hlow j b) _ (hrep j)
    change F (w i k : RowVector d)≤_
    rw [hw]
    have hg := hgap j i k.2
    have hb : level j+2+h/8≤V i-(v+C*u) := by linarith only [hg,(hV i).1,hprior]
    exact hR.2.trans (by linarith only [mul_le_mul_of_nonneg_left hb hη.le])
  have hsame : (fun k ↦ (w i k:RowVector d))=(fun k : Fin i.val ↦ rep k.val) := funext (hw i)
  rw [← hsame] at hy
  obtain ⟨b,hf,hch⟩ := local_hull_chord hη hcap (hloc i) hold y hy
  have hmem : (a i b:RowVector d)∈range (R i) := by rw [heq];exact ⟨b,hf,rfl⟩
  obtain ⟨j,he⟩ := hmem
  exact ⟨j,he ▸ hch⟩
end LastIterate.PackingAlternative
