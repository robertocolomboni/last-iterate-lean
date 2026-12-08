module

public import LastIterate.Cross.FailureSum

/-! A crossing starts a comparison only when admissible and all earlier
comparisons have closed strictly before it. Stopping the proof construction
at the first overlap has no effect on good paths: the overlap witnesses
a failed variation estimate for an already open comparison. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory

variable {Ω : Type*} {m c : ℕ}

@[expose] def activeCell (τ : Fin m → Ω → ℕ) (ok : Fin m → ℕ → Set Ω)
    (close : Fin m → ℕ → ℕ) (i : Fin m) (s : ℕ) : Set Ω :=
  {w | τ i w=s ∧ ∀ j ≤ i, τ j w≤s ∧ w∈ok j (τ j w) ∧ ∀ k<j,close k (τ k w)<τ j w}

theorem activeCell_adapted [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ) (τ : Fin m → Ω → ℕ)
    (hτ : ∀ i,IsStoppingTime ℱ (fun w ↦ (τ i w:WithTop ℕ))) (ok : Fin m → ℕ → Set Ω)
    (hm : ∀ i s,MeasurableSet[ℱ s] (ok i s)) (close : Fin m → ℕ → ℕ) (i : Fin m) (s : ℕ) :
    MeasurableSet[ℱ s] (activeCell τ ok close i s) := by
  have heq j u : MeasurableSet[ℱ u] {w | τ j w=u} := by
    simpa using (hτ j).measurableSet_eq_of_countable u
  let cell := fun j (u : Fin (s+1)) ↦ {w | τ j w=u.val}
  have hmcell (j) (u : Fin (s+1)) : MeasurableSet[ℱ s] (cell j u) :=
    ℱ.mono (Nat.le_of_lt_succ u.2) _ (heq j u)
  let prev := fun j (u : Fin (s+1)) ↦ ⋂ k : {k : Fin m // k<j}, ⋃ v : Fin (s+1),
    if close k.val v.val<u.val then cell k.val v else ∅
  have hprev j u : MeasurableSet[ℱ s] (prev j u) := by
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iUnion
    intro v
    split_ifs
    · exact hmcell _ _
    · exact @MeasurableSet.empty Ω (ℱ s)
  let clause := fun j ↦ ⋃ u : Fin (s+1), (cell j u ∩ ok j u.val) ∩ prev j u
  have hclause j : MeasurableSet[ℱ s] (clause j) := MeasurableSet.iUnion fun u ↦
    ((hmcell j u).inter (ℱ.mono (Nat.le_of_lt_succ u.2) _ (hm j u))).inter (hprev j u)
  have he : activeCell τ ok close i s = {w | τ i w=s} ∩ ⋂ j : {j : Fin m // j ≤ i}, clause j.val := by
    ext w
    constructor
    · rintro ⟨hit,h⟩
      refine ⟨hit,mem_iInter.mpr (fun j ↦ ?_)⟩
      obtain ⟨ht,hok,hk⟩ := h j.val j.2
      let u : Fin (s+1) := ⟨τ j.val w,by omega⟩
      refine mem_iUnion.mpr ⟨u,⟨rfl,hok⟩,mem_iInter.mpr (fun k ↦ ?_)⟩
      have hs := (h k.val (k.2.le.trans j.2)).1
      let v : Fin (s+1) := ⟨τ k.val w,by omega⟩
      exact mem_iUnion.mpr ⟨v,by rw [ite_eq_left (hk k.val k.2)];rfl⟩
    · rintro ⟨hit,h⟩
      refine ⟨hit,fun j hji ↦ ?_⟩
      obtain ⟨u,⟨hju,hok⟩,hp⟩ := mem_iUnion.mp (mem_iInter.mp h ⟨j,hji⟩)
      change τ j w=u.val at hju
      refine ⟨hju.trans_le (Nat.le_of_lt_succ u.2),hju ▸ hok,fun k hkj ↦ ?_⟩
      obtain ⟨v,hv⟩ := mem_iUnion.mp (mem_iInter.mp hp ⟨k,hkj⟩)
      by_cases hc : close k v.val<u.val
      · simp only [hc,↓reduceIte] at hv
        exact (show τ k w=v.val from hv) ▸ (hju ▸ hc)
      · simp only [hc,↓reduceIte] at hv
        exact hv.elim
  rw [he]
  exact (heq i s).inter (MeasurableSet.iInter (fun j ↦ hclause j.val))

/-- If all levels were reached by c with admissible starts and every active
cell's interval obeys its variation bound, then each of the actual first
crossing dates really does start a comparison. Neither active nor the
non-overlap of the intervals is a premise. -/
theorem all_active_of_variation (V : ℕ → Ω → ℝ) (level : Fin m → ℝ) (ok : Fin m → ℕ → Set Ω)
    (close : Fin m → ℕ → ℕ) (w : Ω) (v : ℝ) (hv : 0≤v)
    (hgap : ∀ k j,k<j → level k+2+v<level j) (hstart : ∀ i,V 0 w<level i)
    (hjump : ∀ s<c, |V (s+1) w-V s w|≤2) :
    let τ := fun i ↦ firstCross V c (level i)
    (∀ i,τ i w≤c ∧ w∈ok i (τ i w)) →
    (∀ i,w∈activeCell τ ok close i (τ i w) →
      ∀ t,τ i w≤t → t≤close i (τ i w) → |V t w-V (τ i w) w|≤v) →
    ∀ i,w∈activeCell τ ok close i (τ i w) := by
  intro τ hhit hvar i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine ⟨rfl,fun j hji ↦ ?_⟩
    have mon {k j : Fin m} (h : k≤j) : τ k w≤τ j w := by
      rcases h.eq_or_lt with rfl|hlt
      · rfl
      · exact firstCross_mono (by linarith only [hgap _ _ hlt,hv]) w
    refine ⟨mon hji,(hhit j).2,fun k hkj ↦ ?_⟩
    have hprior := ih k (hkj.trans_le hji)
    have hbefore := firstCross_visit (hstart k) hjump (hhit k).1
    have hafter := firstCross_visit (hstart j) hjump (hhit j).1
    by_contra! hh
    have hlocal := hvar k hprior _ (mon hkj.le) hh
    linarith only [hgap _ _ hkj,hbefore.2,hafter.1,(abs_le.mp hlocal).2]

end LastIterate.Cross
