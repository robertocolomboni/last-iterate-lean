module

public import LastIterate.Cross.PriorRun
public import LastIterate.Cross.BadStarts

/-! Filtration-correct candidate lists. Retain every passing point,
padding failing slots by a passing point if one exists, or by a fixed
feasible singleton otherwise. Padding changes neither the retained set
nor its convex hull. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory ProbabilityTheory

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {r : ℕ}

@[expose] noncomputable def retainedIndex (a : Fin r → Bool) (i : Fin r) : Option (Fin r) :=
  open Classical in
  if a i=true then some i else if h : ∃ j,a j=true then some h.choose else none

theorem retainedIndex_self {a : Fin r → Bool} {i : Fin r} (hi : a i=true) : retainedIndex a i=some i := by
  simp [retainedIndex,hi]

theorem retainedIndex_pass {a : Fin r → Bool} (i : Fin r) (h : ∃ j,a j=true) :
    ∃ j,retainedIndex a i=some j ∧ a j=true := by
  by_cases hi : a i=true
  · exact ⟨i,retainedIndex_self hi,hi⟩
  · exact ⟨h.choose,by simp [retainedIndex,hi,h],h.choose_spec⟩

@[expose] noncomputable def candidateRow (fallback : E) (X : Fin r → Ω → E)
    (pass : Fin r → Set Ω) (w : Ω) (i : Fin r) : E :=
  open Classical in
  (retainedIndex (fun j ↦ if w∈pass j then true else false) i).elim fallback (fun j ↦ X j w)

omit mΩ [MeasurableSpace E] in
theorem candidateRow_range (fallback : E) (X : Fin r → Ω → E) (pass : Fin r → Set Ω) (w : Ω)
    (hpass : ∃ j,w∈pass j) : range (candidateRow fallback X pass w) = {y | ∃ j,w∈pass j ∧ X j w=y} := by
  classical
  let a := fun j ↦ if w∈pass j then true else false
  have ha j : a j=true ↔ w∈pass j := by simp [a]
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj,hh⟩ := retainedIndex_pass i (hpass.imp (fun j hw ↦ (ha j).mpr hw))
    refine ⟨j,(ha j).mp hh,?_⟩
    change _=(retainedIndex a i).elim _ _
    rw [hj];rfl
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i,?_⟩
    change (retainedIndex a i).elim _ _=_
    rw [retainedIndex_self ((ha i).mpr hi)];rfl

omit mΩ [MeasurableSpace E] in
theorem candidateRow_empty (fallback : E) (X : Fin r → Ω → E) (pass : Fin r → Set Ω) (w : Ω)
    (hn : ¬ ∃ j,w∈pass j) (i : Fin r) : candidateRow fallback X pass w i=fallback := by
  classical
  simp [candidateRow,retainedIndex,not_exists.mp hn]

theorem candidateRow_measurable (fallback : E) (X : Fin r → Ω → E) (hX : ∀ i,Measurable (X i))
    (pass : Fin r → Set Ω) (hp : ∀ i,MeasurableSet (pass i)) :
    Measurable (candidateRow fallback X pass) := by
  classical
  let : MeasurableSpace (Option (Fin r)) := ⊤
  let : DiscreteMeasurableSpace (Option (Fin r)) := ⟨fun _ ↦ trivial⟩
  let mask := fun w j ↦ if w∈pass j then true else false
  have hmask : Measurable mask := Measurable.of_eval (fun j ↦ measurable_const.ite (hp j) measurable_const)
  apply Measurable.of_eval
  intro i
  let idx := fun w ↦ retainedIndex (mask w) i
  have hidx : Measurable idx := (measurable_of_finite (fun a ↦ retainedIndex a i)).comp hmask
  intro B hB
  have hf j : Measurable (fun w : Ω ↦ (j : Option (Fin r)).elim fallback (fun l ↦ X l w)) := by
    cases j with
    | none => exact measurable_const
    | some l => exact hX l
  have he : (fun w ↦ candidateRow fallback X pass w i) ⁻¹' B =
      ⋃ j : Option (Fin r), (idx ⁻¹' {j}) ∩ {w | j.elim fallback (fun l ↦ X l w)∈B} := by
    ext w
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨idx w,rfl,h⟩
    · intro h
      obtain ⟨j,hj,hh⟩ := mem_iUnion.mp h
      change idx w=j at hj
      change (idx w).elim fallback (fun l ↦ X l w) ∈ B
      rwa [hj]
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ (hidx (measurableSet_singleton j)).inter (hf j hB)

end LastIterate.Cross
