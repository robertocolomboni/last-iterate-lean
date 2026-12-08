module
public import LastIterate.Refined.Provisional

/-! The prior seen labels on a genuine later opening are exactly the
initial segment of the terminal accepted-label set (for verification
only). Its final member is committed at the current forecast. -/
@[expose] public section
namespace LastIterate.Refined
open Set Cross Panel.Commit
variable {Ω E : Type*} {m r : ℕ}

theorem prefix_order (A : Finset (Fin m)) (k : Fin A.card) :
    let e := A.orderEmbOfFin rfl
    let D := A.filter (·<e k)
    ∃ hx : D.card=k.val,∀ j : Fin k.val,D.orderEmbOfFin hx j=e ⟨j.val,j.2.trans k.2⟩ := by
  classical
  intro e D
  let f (j : Fin k.val) := e ⟨j.val,j.2.trans k.2⟩
  have hf : StrictMono f := fun _ _ h ↦ e.strictMono h
  have hmem j : f j∈D := Finset.mem_filter.mpr ⟨A.orderEmbOfFin_mem rfl _,e.strictMono j.2⟩
  have he : Finset.univ.image f=D := by
    ext i
    constructor
    · rintro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact hmem j
    · rintro h
      obtain ⟨hi,hlt⟩ := Finset.mem_filter.mp h
      obtain ⟨l,hl⟩ := (A.orderIsoOfFin rfl).surjective ⟨i,hi⟩
      have el : e l=i := congrArg Subtype.val hl
      have hlk : l<k := e.lt_iff_lt.mp (el ▸ hlt)
      exact Finset.mem_image.mpr ⟨⟨l.val,hlk⟩,Finset.mem_univ _,el⟩
  have hc : D.card=k.val := by rw [← he,Finset.card_image_of_injective _ hf.injective];simp
  exact ⟨hc,fun j ↦ (congrFun (Finset.orderEmbOfFin_unique hc hmem hf) j).symm⟩

noncomputable def accepted (τ : Fin m → Ω → ℕ) (c : ℕ) (acc : Fin m → ℕ → Set Ω) (w : Ω) :=
  open Classical in Finset.univ.filter (fun j ↦ τ j w≤c ∧ w∈acc j (τ j w))

theorem seen_prefix {τ : Fin m → Ω → ℕ} {c d : ℕ} {close : ℕ → ℕ} {acc : Fin m → ℕ → Set Ω}
    {i : Fin m} {w : Ω} (hclosed : ∀j∈accepted τ c acc w,j < i → close (τ j w)≤d) :
    seen τ c close acc i d w=(accepted τ c acc w).filter (· < i) := by
  classical
  ext j
  rw [seen_iff,Finset.mem_filter]
  constructor
  · rintro ⟨h,hh,_,ha⟩
    exact ⟨by simp [accepted,hh,ha],h⟩
  · rintro ⟨ha,h⟩
    have h' := hclosed j ha h
    simp only [accepted,Finset.mem_filter,Finset.mem_univ,true_and] at ha
    exact ⟨h,ha.1,h',ha.2⟩

noncomputable def finalRep (g : (j : ℕ) → Data E (r+1) j → E) (τ : Fin m → Ω → ℕ)
    (A : Finset (Fin m)) (center : Fin m → ℕ → Ω → E) (row : Fin m → ℕ → Ω → Fin (r+1) → E)
    (x₀ : E) (terminal : Ω → E) (w : Ω) (j : ℕ) : E :=
  compressedRep g A (fun i ω ↦ center i (τ i ω) ω) (fun i ω ↦ row i (τ i ω) ω) terminal x₀ j w

theorem actual_rep_agreement (g : (j : ℕ) → Data E (r+1) j → E) (τ : Fin m → Ω → ℕ)
    (c : ℕ) (close : ℕ → ℕ) (acc : Fin m → ℕ → Set Ω) (center : Fin m → ℕ → Ω → E)
    (row : Fin m → ℕ → Ω → Fin (r+1) → E) (x₀ : E) (terminal : Ω → E) (d : ℕ) (w : Ω)
    (i : Fin m) (s : ℕ) (hdate : τ i w=s) (hclosed : ∀j∈accepted τ c acc w,j < i → close (τ j w)≤d) :
    let A := accepted τ c acc w
    ∀ k : Fin A.card, A.orderEmbOfFin rfl k=i → ∀j : Fin k.val,
      panelList g τ c close acc center row x₀ i d (center i s) w
        ⟨j.val,j.2.trans_le (k.2.le.trans (by simpa using Finset.card_le_univ A))⟩ =
      finalRep g τ A center row x₀ terminal w j.val := by
  classical
  intro A k hki j
  let D := A.filter (· < i)
  have hD : seen τ c close acc i d w=D := seen_prefix hclosed
  have hx := prefix_order A k
  dsimp only at hx
  rw [hki] at hx
  obtain ⟨hc,hi⟩ := hx
  change D.card=k.val at hc
  have hD₀ : D.Nonempty := Finset.card_pos.mp (hc ▸ Nat.zero_lt_of_lt j.2)
  have hid (u : ℕ) (hu : u<k.val) :
      D.orderEmbOfFin rfl ⟨u,hc ▸ hu⟩=A.orderEmbOfFin rfl ⟨u,hu.trans k.2⟩ := hi ⟨u,hu⟩
  have hm (u : ℕ) (hu : u<k.val) :
      let a := A.orderEmbOfFin rfl ⟨u,hu.trans k.2⟩
      a∈A ∧ a < i := ⟨A.orderEmbOfFin_mem rfl _,hki ▸ (A.orderEmbOfFin rfl).strictMono hu⟩
  have he (u : ℕ) (hu : u<k.val) :
      let a := A.orderEmbOfFin rfl ⟨u,hu.trans k.2⟩
      a < i ∧ τ a w≤c ∧ close (τ a w)≤d := by
    intro a
    obtain ⟨ha,hl⟩ := hm u hu
    exact ⟨hl,(Finset.mem_filter.mp ha).2.1,hclosed _ ha hl⟩
  unfold panelList
  rw [hD]
  simp only [padded,hD₀,ite_true,show j.val<D.card by omega]
  change compressedRep g D _ _ _ x₀ j.val w=_
  apply repSeq_agrees
  · intro u hu
    have hk' : u+1≤k.val := by omega
    have hau : u+1<A.card := hk'.trans_lt k.2
    by_cases hlt : u+1<k.val
    · have hdu : u+1<D.card := hc ▸ hlt
      simp only [dite_eq_left hdu,dite_eq_left hau,hid _ hlt]
      obtain ⟨hl,ht,hd⟩ := he _ hlt
      exact oldAt_true τ c close center x₀ _ _ _ w hl ht hd
    · have hd : ¬u+1<D.card := by omega
      have ei : A.orderEmbOfFin rfl ⟨u+1,hau⟩=i := (congrArg (A.orderEmbOfFin rfl)
        (Fin.ext (le_antisymm hk' (le_of_not_gt hlt)) : (⟨u+1,hau⟩ : Fin A.card)=k)).trans hki
      simp only [dite_eq_right hd,dite_eq_left hau,ei,hdate]
  · intro u hu
    have hl : u<k.val := hu.trans_lt j.2
    have hd := hc ▸ hl
    have ha := hl.trans k.2
    simp only [dite_eq_left hd,dite_eq_left ha,hid _ hl]
    obtain ⟨hh,ht,hc'⟩ := he _ hl
    exact oldAt_true τ c close row (fun _ ↦ x₀) _ _ _ w hh ht hc'

end LastIterate.Refined
