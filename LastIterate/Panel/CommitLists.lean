module
public import LastIterate.Panel.Commitment

/-! Lists of variable length known at the commitment date. A nonempty list
has length k+1; the older list has arbitrary length m. Use the countable
disjoint union of their product Borel spaces, not a completion of the
sample sigma algebra. -/
public section
namespace LastIterate.Panel.Commit
open Set Real MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {H : Set E} {F : E → ℝ}

abbrev PastLists (E : Type*) := Σ l : ℕ × ℕ, Data E (l.1+1) l.2

/-- A choice is certified only if it lies in the actual hull, uses the
first point on the fallback cases, and has the stated error for all
later centers and all admissible parameters. -/
@[expose] def Certifies {k m : ℕ} (H : Set E) (F : E → ℝ) (p : Data E (k+1) m) (z : E) : Prop :=
  z ∈ convexHull ℝ (range p.2.1) ∧ (p∉good → z = p.2.1 0) ∧
  ∀ (x : E) (J : ℕ) (B h η : ℝ), 0<J → 0<η → 1≤B → 8*B^2≤h →
    p.1∈H → (∀ i, p.2.1 i∈H) → (∀ i, p.2.2 i∈H) →
    supportSlope H F p.1 ≤ B/sqrt J → ‖x-p.1‖ ≤ B*η*sqrt J →
    (∀ y∈convexHull ℝ (range p.2.1) ∪ range p.2.2, F y ≤ F p.1-η*h/2) →
    score (convexHull ℝ (range p.2.2)) x z ≤
      sInf (score (convexHull ℝ (range p.2.2)) x '' convexHull ℝ (range p.2.1)) + 16*B^2/h

theorem commit_all_lists (o : ProxObjective H F) :
    ∃ g : PastLists E → E, Measurable g ∧ ∀ p, Certifies H F p.2 (g p) := by
  have fiber (l : ℕ × ℕ) : ∃ g : Data E (l.1+1) l.2 → E, Measurable g ∧ ∀ p, Certifies H F p (g p) := by
    obtain ⟨g,hg,hm,hbad,hr⟩ := cross_commit o (0:Fin (l.1+1))
      (fun p : Data E (l.1+1) l.2 ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2)
      measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    exact ⟨g,hg,fun p ↦ ⟨hm p,hbad p,hr p⟩⟩
  choose g hg hr using fiber
  refine ⟨fun p ↦ g p.1 p.2,?_,fun p ↦ hr p.1 p.2⟩
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr (fun l ↦ hg l hs)

/-- The boxed result, including possibly random sizes of the two lists.
Choose Ω's measurable space to be precisely the sigma-field at n-J. -/
theorem cross_commit_predictable {Ω : Type*} [MeasurableSpace Ω] (o : ProxObjective H F)
    (past : Ω → PastLists E) (hm : Measurable past) :
    ∃ rep : Ω → E, Measurable rep ∧ ∀ ω, Certifies H F (past ω).2 (rep ω) := by
  obtain ⟨g,hg,h⟩ := commit_all_lists o
  exact ⟨g ∘ past,hg.comp hm,fun ω ↦ h (past ω)⟩

end LastIterate.Panel.Commit
