module

public import LastIterate.Cross.FilteredRow
public import LastIterate.Cross.ActiveCells

/-! Read a full data-dependent record at a fixed information date.
If that record is not yet available it is replaced by a genuine fixed
fallback, not read speculatively and discarded afterwards. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory

variable {Ω X : Type*}

@[expose] noncomputable def readBy (τ : Ω → ℕ) (valid : ℕ → Prop) (reveal : ℕ → ℕ)
    (record : ℕ → Ω → X) (fallback : X) (d : ℕ) (w : Ω) : X :=
  open Classical in
  if valid (τ w) ∧ reveal (τ w)≤d then record (τ w) w else fallback

theorem readBy_eq {τ : Ω → ℕ} {valid : ℕ → Prop} {reveal : ℕ → ℕ} (rec : ℕ → Ω → X)
    (fallback : X) {d : ℕ} {w : Ω} (hv : valid (τ w)) (hr : reveal (τ w)≤d) :
    readBy τ valid reveal rec fallback d w=rec (τ w) w := by simp [readBy,hv,hr]

theorem readBy_measurable [mΩ : MeasurableSpace Ω] [MeasurableSpace X] (ℱ : Filtration ℕ mΩ)
    (τ : Ω → ℕ) (hτ : IsStoppingTime ℱ (fun w ↦ (τ w:WithTop ℕ))) (valid : ℕ → Prop)
    (reveal : ℕ → ℕ) (hbefore : ∀ s,valid s → s≤reveal s) (record : ℕ → Ω → X)
    (hrec : ∀ s,valid s → Measurable[ℱ (reveal s)] (record s)) (fallback : X) (d : ℕ) :
    Measurable[ℱ d] (readBy τ valid reveal record fallback d) := by
  classical
  let D := {s : ℕ // valid s ∧ reveal s≤d}
  let H := ⋃ s : D, {w | τ w=s.val}
  have heq (s : D) : MeasurableSet[ℱ d] {w | τ w=s.val} := by
    apply ℱ.mono ((hbefore _ s.2.1).trans s.2.2)
    simpa using hτ.measurableSet_eq_of_countable s.val
  have hH : MeasurableSet[ℱ d] H := MeasurableSet.iUnion heq
  have hiff w : w∈H ↔ valid (τ w) ∧ reveal (τ w)≤d := by
    constructor
    · intro h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      exact (show τ w=s.val from hs) ▸ s.2
    · intro h
      exact mem_iUnion.mpr ⟨⟨τ w,h⟩,rfl⟩
  intro B hB
  have he : readBy τ valid reveal record fallback d ⁻¹' B =
      (⋃ s : D,{w | τ w=s.val} ∩ record s.val ⁻¹' B) ∪ (Hᶜ ∩ (fun _ : Ω ↦ fallback) ⁻¹' B) := by
    ext w
    by_cases hw : w∈H
    · have hh := (hiff w).mp hw
      constructor
      · intro h
        refine Or.inl (mem_iUnion.mpr ⟨⟨τ w,hh⟩,rfl,?_⟩)
        simpa [readBy,hh] using h
      · rintro (h|h)
        · obtain ⟨s,hs,hval⟩ := mem_iUnion.mp h
          change τ w=s.val at hs
          simpa [readBy,hh,← hs] using hval
        · exact (h.1 hw).elim
    · have hn := mt (hiff w).mpr hw
      constructor
      · intro h
        exact Or.inr ⟨hw,by simpa [readBy,hn] using h⟩
      · rintro (h|h)
        · obtain ⟨s,hs,_⟩ := mem_iUnion.mp h
          exact (hw (mem_iUnion.mpr ⟨s,hs⟩)).elim
        · simpa [readBy,hn] using h.2
  rw [he]
  exact (MeasurableSet.iUnion (fun s ↦ (heq s).inter (ℱ.mono s.2.2 _ (hrec _ s.2.1 hB)))).union
    (hH.compl.inter (measurable_const hB))

end LastIterate.Cross
