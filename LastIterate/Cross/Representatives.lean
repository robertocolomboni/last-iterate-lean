module

public import LastIterate.Cross.Candidates
public import LastIterate.Panel.CommitLists

/-! Recursively append the preceding hull's Borel commitment. Each call
uses the current forecast, the preceding list, and only representatives
already chosen. Agreement on the finitely many past inputs implies
agreement of all earlier commitments, including after censoring. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory Panel.Commit

variable {Ω E : Type*} {r : ℕ}

@[expose] noncomputable def repSeq (g : (j : ℕ) → Data E (r+1) j → E)
    (center : ℕ → Ω → E) (row : ℕ → Ω → Fin (r+1) → E) (j : ℕ) (w : Ω) : E :=
  g j (center j w, row j w, fun i ↦ repSeq g center row i.val w)
termination_by j
decreasing_by exact i.isLt

theorem repSeq_agrees (g : (j : ℕ) → Data E (r+1) j → E) (center center' : ℕ → Ω → E)
    (row row' : ℕ → Ω → Fin (r+1) → E) (j : ℕ) (w : Ω)
    (hc : ∀ k≤j,center k w=center' k w) (hr : ∀ k≤j,row k w=row' k w) :
    repSeq g center row j w=repSeq g center' row' j w := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [repSeq,repSeq,hc j le_rfl,hr j le_rfl]
    congr 3
    funext i
    exact ih i.val i.2 (fun k hk ↦ hc k (hk.trans i.2.le)) (fun k hk ↦ hr k (hk.trans i.2.le))

theorem repSeq_measurable [MeasurableSpace Ω] [MeasurableSpace E]
    (g : (j : ℕ) → Data E (r+1) j → E) (hg : ∀ j,Measurable (g j)) (center : ℕ → Ω → E)
    (row : ℕ → Ω → Fin (r+1) → E) (j : ℕ) (hc : ∀ k≤j,Measurable (center k))
    (hr : ∀ k≤j,Measurable (row k)) : Measurable (repSeq g center row j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hp : Measurable (fun w (i : Fin j) ↦ repSeq g center row i.val w) :=
      Measurable.of_eval (fun i ↦ ih i.val i.2 (fun k hk ↦ hc k (hk.trans i.2.le)) (fun k hk ↦ hr k (hk.trans i.2.le)))
    have ht := (hg j).comp ((hc j le_rfl).prodMk ((hr j le_rfl).prodMk hp))
    have he : repSeq g center row j = fun w ↦ g j (center j w,row j w, fun i ↦ repSeq g center row i.val w) :=
      funext (fun w ↦ repSeq.eq_1 _ _ _ _ w)
    rw [he]
    exact ht

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {H : Set E} {F : E → ℝ}

/-- One publicly measurable deterministic selector for each prefix length
is fixed before any observations. -/
theorem commitment_maps (o : ProxObjective H F) (r : ℕ) :
    ∃ g : (j : ℕ) → Data E (r+1) j → E, (∀ j,Measurable (g j)) ∧ ∀ j p,Certifies H F p (g j p) := by
  have h j : ∃ g : Data E (r+1) j → E,Measurable g ∧ ∀ p,Certifies H F p (g p) :=
    cross_commit_predictable o (fun p : Data E (r+1) j ↦ (⟨(r,j),p⟩ : PastLists E))
      (fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs (r,j))
  choose g hg hp using h
  exact ⟨g,hg,hp⟩

end LastIterate.Cross
