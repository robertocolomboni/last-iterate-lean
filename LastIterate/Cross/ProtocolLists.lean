module

public import LastIterate.Cross.ReadBy
public import LastIterate.Cross.Representatives

/-! The local panel at a deterministic cell gets an everywhere
past-measurable earlier list. On that actual active cell this list
coincides with the single global sequence of previously locked choices.
No event involving the terminal point or successful tests enters the
assembly or the measurability proof. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory Panel.Commit

variable {Ω E : Type*} {r M c : ℕ}

@[expose] noncomputable def protocolRep (g : (j : ℕ) → Data E (r+1) j → E)
    (τ : ℕ → Ω → ℕ) (center : ℕ → ℕ → Ω → E) (row : ℕ → ℕ → Ω → Fin (r+1) → E) : ℕ → Ω → E :=
  repSeq g (fun j w ↦ center (j+1) (τ (j+1) w) w) (fun j w ↦ row j (τ j w) w)

@[expose] noncomputable def panelPrefix (g : (j : ℕ) → Data E (r+1) j → E)
    (τ : ℕ → Ω → ℕ) (c : ℕ) (anchor close : ℕ → ℕ) (center : ℕ → ℕ → Ω → E)
    (row : ℕ → ℕ → Ω → Fin (r+1) → E) (fallback : E) (i s : ℕ) (w : Ω) (k : Fin i) : E :=
  repSeq g
    (fun j ↦ readBy (τ (j+1)) (·≤c) anchor (center (j+1)) fallback (anchor s))
    (fun j ↦ readBy (τ j) (·≤c) close (row j) (fun _ ↦ fallback) (anchor s)) k.val w

theorem panelPrefix_adapted [mΩ : MeasurableSpace Ω] [MeasurableSpace E] (ℱ : Filtration ℕ mΩ)
    (g : (j : ℕ) → Data E (r+1) j → E) (hg : ∀ j,Measurable (g j))
    (τ : ℕ → Ω → ℕ) (hτ : ∀ k, IsStoppingTime ℱ (fun w ↦ (τ k w:WithTop ℕ)))
    (anchor close : ℕ → ℕ) (ha : ∀ s≤c,s≤anchor s) (hc : ∀ s≤c,s≤close s)
    (center : ℕ → ℕ → Ω → E) (row : ℕ → ℕ → Ω → Fin (r+1) → E) (fallback : E) (i s : ℕ)
    (hcen : ∀ k ≤ i,∀ t≤c, Measurable[ℱ (anchor t)] (center k t))
    (hrow : ∀ k < i,∀ t≤c, Measurable[ℱ (close t)] (row k t)) :
    Measurable[ℱ (anchor s)] (panelPrefix g τ c anchor close center row fallback i s) := by
  apply @Measurable.of_eval Ω (Fin i) (fun _ ↦ E) (ℱ (anchor s)) _
  intro k
  apply @repSeq_measurable Ω E r (ℱ (anchor s)) _ g hg
  · intro j hj
    exact readBy_measurable ℱ _ (hτ _) _ _ ha _ (hcen _ (by omega)) _ _
  · intro j hj
    exact readBy_measurable ℱ _ (hτ _) _ _ hc _ (hrow _ (by omega)) _ _

theorem panelPrefix_on_cell (g : (j : ℕ) → Data E (r+1) j → E) (τ : ℕ → Ω → ℕ)
    (anchor close : ℕ → ℕ) (ha : ∀ s≤c,s≤anchor s) (hc : ∀ s≤c,anchor s≤close s)
    (center : ℕ → ℕ → Ω → E) (row : ℕ → ℕ → Ω → Fin (r+1) → E) (fallback : E)
    (ok : Fin M → ℕ → Set Ω) (i : Fin M) {s : ℕ} (hs : s≤c) {w : Ω}
    (hw : w∈activeCell (fun j : Fin M ↦ τ j.val) ok (fun _ ↦ close) i s) :
    panelPrefix g τ c anchor close center row fallback i.val s w =
      fun k : Fin i.val ↦ protocolRep g τ center row k.val w := by
  have hit : τ i.val w=s := hw.1
  have prev (k : Fin M) (hk : k < i) : close (τ k.val w)<s := hit ▸ (hw.2 i le_rfl).2.2 k hk
  funext k
  apply repSeq_agrees
  · intro j hj
    let l : Fin M := ⟨j+1,by omega⟩
    have hl : l ≤ i := by change j+1 ≤ i.val;omega
    have ht : τ l.val w≤c := ((hw.2 l hl).1).trans hs
    apply readBy_eq _ _ ht
    rcases hl.eq_or_lt with eq|lt
    · exact (congrArg anchor ((congrArg (fun a : Fin M ↦ τ a.val w) eq).trans hit)).le
    · exact ((hc _ ht).trans (prev l lt).le).trans (ha _ hs)
  · intro j hj
    let l : Fin M := ⟨j,by omega⟩
    have hl : l < i := hj.trans_lt k.2
    exact readBy_eq _ _ (((hw.2 l hl.le).1).trans hs) ((prev l hl).le.trans (ha _ hs))

end LastIterate.Cross
