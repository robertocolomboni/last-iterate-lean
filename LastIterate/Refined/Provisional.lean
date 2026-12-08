module
public import LastIterate.Refined.SavedList

/-! Censor the entire saved state at an anchor. A finite measurable
partition over the earlier accepted labels deals with the variable length
of U; the panel input has fixed length without conditioning on that length. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Panel.Commit Cross
variable {Ω E : Type*} {m r c : ℕ}

noncomputable def oldAt {X : Type*} (τ : Fin m → Ω → ℕ) (c : ℕ) (close : ℕ → ℕ)
    (record : Fin m → ℕ → Ω → X) (default : X) (i : Fin m) (d : ℕ) (j : Fin m) : Ω → X :=
  if j < i then readBy (τ j) (·≤c) close (record j) default d else fun _ ↦ default

theorem oldAt_measurable {X : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ)
    (τ : Fin m → Ω → ℕ) (hτ : ∀j,IsStoppingTime ℱ (fun w ↦ (τ j w:WithTop ℕ)))
    (close : ℕ → ℕ) (hc : ∀s≤c,s≤close s) (record : Fin m → ℕ → Ω → X) (default : X)
    (i : Fin m) (d : ℕ) (hr : ∀j < i,∀s≤c,Measurable[ℱ (close s)] (record j s)) (j : Fin m) :
    Measurable[ℱ d] (oldAt τ c close record default i d j) := by
  unfold oldAt
  split_ifs with h
  · exact readBy_measurable ℱ _ (hτ j) _ _ hc _ (hr j h) _ _
  · exact measurable_const

theorem oldAt_true {X : Type*} (τ : Fin m → Ω → ℕ) (c : ℕ) (close : ℕ → ℕ)
    (record : Fin m → ℕ → Ω → X) (default : X) (i j : Fin m) (d : ℕ) (w : Ω)
    (hj : j < i) (hc : τ j w≤c) (hd : close (τ j w)≤d) :
    oldAt τ c close record default i d j w=record j (τ j w) w := by
  simp [oldAt,hj,readBy,hc,hd]

noncomputable def panelList (g : (j : ℕ) → Data E (r+1) j → E)
    (τ : Fin m → Ω → ℕ) (c : ℕ) (close : ℕ → ℕ)
    (accept : Fin m → ℕ → Set Ω) (center : Fin m → ℕ → Ω → E)
    (row : Fin m → ℕ → Ω → Fin (r+1) → E) (x₀ : E) (i : Fin m) (d : ℕ) (now : Ω → E)
    (w : Ω) : Fin m → E :=
  let A := seen τ c close accept i d w
  let f := compressedRep g A (oldAt τ c close center x₀ i d) (oldAt τ c close row (fun _ ↦ x₀) i d) now x₀
  padded A f x₀ w

theorem panelList_measurable [MeasurableSpace E] [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ)
    (g : (j : ℕ) → Data E (r+1) j → E) (hg : ∀j,Measurable (g j))
    (τ : Fin m → Ω → ℕ) (hτ : ∀j,IsStoppingTime ℱ (fun w ↦ (τ j w:WithTop ℕ)))
    (close : ℕ → ℕ) (hc : ∀s≤c,s≤close s) (accept : Fin m → ℕ → Set Ω)
    (center : Fin m → ℕ → Ω → E) (row : Fin m → ℕ → Ω → Fin (r+1) → E) (x₀ : E) (i : Fin m)
    (ha : ∀j < i,∀s≤c,MeasurableSet[ℱ (close s)] (accept j s))
    (hcen : ∀j < i,∀s≤c,Measurable[ℱ (close s)] (center j s))
    (hrow : ∀j < i,∀s≤c,Measurable[ℱ (close s)] (row j s))
    (d : ℕ) (now : Ω → E) (hn : Measurable[ℱ d] now) :
    Measurable[ℱ d] (panelList g τ c close accept center row x₀ i d now) := by
  classical
  let C := oldAt τ c close center x₀ i d
  let R := oldAt τ c close row (fun _ ↦ x₀) i d
  let T := seen τ c close accept i d
  let f := fun A ↦ compressedRep g A C R now x₀
  have hc' j : Measurable[ℱ d] (C j) := oldAt_measurable ℱ τ hτ close hc center x₀ i d hcen j
  have hr' j : Measurable[ℱ d] (R j) := oldAt_measurable ℱ τ hτ close hc row _ i d hrow j
  have hf (A : Finset (Fin m)) (k : ℕ) : Measurable[ℱ d] (f A k) :=
    @compressedRep_measurable Ω E m r (ℱ d) _ g hg A C R now x₀ (fun j _ ↦ hc' j) (fun j _ ↦ hr' j) hn k
  apply @Measurable.of_eval Ω (Fin m) (fun _ ↦ E) (ℱ d) _
  intro k S hS
  let G (A : Finset (Fin m)) := fun w ↦ padded A (f A) x₀ w k
  have hG A : Measurable[ℱ d] (G A) := by
    dsimp only [G,padded];split_ifs <;> first | exact hf A _ | exact measurable_const
  have he : {w | panelList g τ c close accept center row x₀ i d now w k∈S}=
      ⋃ A, {w | T w=A}∩G A ⁻¹' S := by
    ext w
    constructor
    · exact fun h ↦ mem_iUnion.mpr ⟨T w,rfl,h⟩
    · intro h
      obtain ⟨A,he,hv⟩ := mem_iUnion.mp h
      change T w=A at he
      change G (T w) w∈S
      exact he ▸ hv
  change MeasurableSet[ℱ d] {w | panelList g τ c close accept center row x₀ i d now w k∈S}
  rw [he]
  exact MeasurableSet.iUnion fun A ↦ (seen_cell_measurable ℱ τ hτ close hc accept i ha d A).inter (hG A hS)

end LastIterate.Refined
