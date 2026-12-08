module
public import LastIterate.Cross.ProtocolLists
public import LastIterate.Refined.OrdinaryHits

/-! An accepted opening contributes a bank row only once it closes. A
discarded comparison leaves the saved pair unchanged. The provisional
list is computed from the ordered earlier *accepted* stages, using only
records readable by the current anchor. It can be supplied to the fixed
panel with deterministic length by repeating its first point. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Panel.Commit Cross
variable {Ω E : Type*} {m r c : ℕ}

noncomputable def seen (τ : Fin m → Ω → ℕ) (c : ℕ) (close : ℕ → ℕ)
    (accept : Fin m → ℕ → Set Ω) (i : Fin m) (d : ℕ) (w : Ω) : Finset (Fin m) :=
  open Classical in Finset.univ.filter (fun j ↦ j < i ∧ ∃s, τ j w=s ∧ s≤c ∧ close s≤d ∧ w∈accept j s)

theorem seen_iff (τ : Fin m → Ω → ℕ) (c : ℕ) (close : ℕ → ℕ) (accept : Fin m → ℕ → Set Ω)
    (i j : Fin m) (d : ℕ) (w : Ω) :
    j∈seen τ c close accept i d w ↔ j < i ∧ τ j w≤c ∧ close (τ j w)≤d ∧ w∈accept j (τ j w) := by
  classical
  simp [seen]

theorem seen_cell_measurable [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ) (τ : Fin m → Ω → ℕ)
    (hτ : ∀j,IsStoppingTime ℱ (fun w ↦ (τ j w:WithTop ℕ)))
    (close : ℕ → ℕ) (hc : ∀s≤c,s≤close s) (accept : Fin m → ℕ → Set Ω)
    (i : Fin m) (ha : ∀j < i,∀s≤c,MeasurableSet[ℱ (close s)] (accept j s))
    (d : ℕ) (A : Finset (Fin m)) : MeasurableSet[ℱ d] {w | seen τ c close accept i d w=A} := by
  classical
  have hm j : MeasurableSet[ℱ d] {w | j∈seen τ c close accept i d w} := by
    by_cases hj : j < i
    · let T := {s : ℕ // s≤c ∧ close s≤d}
      have he : {w | j∈seen τ c close accept i d w}=⋃ s : T, {w | τ j w=s.val} ∩ accept j s.val := by
        ext w
        rw [mem_ofPred_eq,seen_iff,Set.mem_iUnion]
        constructor
        · rintro ⟨_,hs,hd,hh⟩
          exact ⟨⟨τ j w,hs,hd⟩,rfl,hh⟩
        · rintro ⟨s,hs,hh⟩
          exact ⟨hj,hs ▸ s.2.1,hs ▸ s.2.2,hs ▸ hh⟩
      rw [he]
      apply MeasurableSet.iUnion
      intro s
      have ht : MeasurableSet[ℱ s.val] {w | τ j w=s.val} := by simpa using (hτ j).measurableSet_eq_of_countable s.val
      exact (ℱ.mono ((hc _ s.2.1).trans s.2.2) _ ht).inter (ℱ.mono s.2.2 _ (ha j hj s.val s.2.1))
    · have e : {w | j∈seen τ c close accept i d w}=∅ := by ext;simp [seen_iff,hj]
      rw [e];exact @MeasurableSet.empty Ω (ℱ d)
  have he : {w | seen τ c close accept i d w=A}=⋂ j : Fin m,
      if j∈A then {w | j∈seen τ c close accept i d w} else {w | j∈seen τ c close accept i d w}ᶜ := by
    ext w
    change seen τ c close accept i d w=A ↔ _
    rw [Set.mem_iInter,Finset.ext_iff]
    apply forall_congr'
    intro j
    by_cases h : j∈A <;> simp [h]
  rw [he]
  exact MeasurableSet.iInter fun j ↦ by split_ifs <;> first | exact hm j | exact (hm j).compl

noncomputable def compressedRep (g : (j : ℕ) → Data E (r+1) j → E) (A : Finset (Fin m))
    (center : Fin m → Ω → E) (row : Fin m → Ω → Fin (r+1) → E) (now : Ω → E) (x₀ : E) :
    ℕ → Ω → E :=
  repSeq g (fun j ↦ if h : j+1<A.card then center (A.orderEmbOfFin rfl ⟨j+1,h⟩) else now)
    (fun j ↦ if h : j<A.card then row (A.orderEmbOfFin rfl ⟨j,h⟩) else fun _ _ ↦ x₀)

theorem compressedRep_measurable [MeasurableSpace Ω] [MeasurableSpace E] (g : (j : ℕ) → Data E (r+1) j → E)
    (hg : ∀j,Measurable (g j)) (A : Finset (Fin m))
    (center : Fin m → Ω → E) (row : Fin m → Ω → Fin (r+1) → E) (now : Ω → E) (x₀ : E)
    (hc : ∀ i∈A,Measurable (center i)) (hr : ∀ i∈A,Measurable (row i)) (hn : Measurable now) (k : ℕ) :
    Measurable (compressedRep g A center row now x₀ k) := by
  apply repSeq_measurable _ hg
  · intro j _
    split_ifs
    · exact hc _ (A.orderEmbOfFin_mem rfl _)
    · exact hn
  · intro j _
    split_ifs
    · exact hr _ (A.orderEmbOfFin_mem rfl _)
    · exact measurable_const

/-- Duplicating a previous representative never introduces a fictitious
point into a nonempty prior hull. The fixed fallback is used only when
there is no earlier accepted comparison. -/
noncomputable def padded (A : Finset (Fin m)) (f : ℕ → Ω → E) (x₀ : E) (w : Ω) (k : Fin m) : E :=
  if A.Nonempty then f (if k.val<A.card then k.val else 0) w else x₀

theorem padded_real (A : Finset (Fin m)) (f : ℕ → Ω → E) (x₀ : E) (w : Ω) (ha : A.Nonempty) :
    Set.range (padded A f x₀ w)=Set.range (fun j : Fin A.card ↦ f j.val w) := by
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    by_cases hk : k.val<A.card
    · exact ⟨⟨k.val,hk⟩,by simp [padded,ha,hk]⟩
    · exact ⟨⟨0,Finset.card_pos.mpr ha⟩,by simp [padded,ha,hk]⟩
  · rintro ⟨j,rfl⟩
    have hcard : A.card≤m := by simpa using Finset.card_le_univ A
    exact ⟨⟨j.val,j.2.trans_le hcard⟩,by simp [padded,ha,j.2]⟩

end LastIterate.Refined
