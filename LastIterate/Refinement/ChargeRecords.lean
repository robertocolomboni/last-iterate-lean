module
public import LastIterate.Refinement.GridEdges
/-! Derived predictable grid records for interval tops and true
within-interval receivers. The disjoint-union identity retains each
actual opened interval once, irrespective of subsequent acceptance. -/
public section
namespace LastIterate.Refinement.IntervalRecords
open Finset Set MeasureTheory
open scoped Classical BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {G : Filtration ℕ mΩ}
abbrev Payload := ℕ → ℕ → Finset ℕ
def InInterval (A : Payload) : Prop := ∀ l k,0<l → l≤k → ∀ N∈A l k,l≤N ∧ N≤k
@[expose] def slice (J : IntervalRecords G n) (A : Payload) (s : ℕ) (w : Ω) : Finset ℕ :=
  match J.pick s w with | none => ∅ | some (l,k) => A l k
theorem mem_slice (J : IntervalRecords G n) (A : Payload) (s N : ℕ) (w : Ω) :
    N∈J.slice A s w ↔ ∃ l k,J.pick s w=some (l,k) ∧ N∈A l k := by
  cases h : J.pick s w with
  | none => simp [slice,h]
  | some v => obtain ⟨l,k⟩ := v; simp [slice,h]
@[expose] noncomputable def derived (J : IntervalRecords G n) (A : Payload) (ha : InInterval A) : GridRecords G n where
  grid := J.slice A
  revealed s N := by
    have e : {w | N∈J.slice A s w}=⋃ l,⋃ k,⋃ (_ : N∈A l k),{w | J.pick s w=some (l,k)} := by
      ext w; simp only [mem_ofPred_eq,J.mem_slice,mem_iUnion]; aesop
    rw [e]; exact .iUnion fun l ↦ .iUnion fun k ↦ .iUnion fun _ ↦ J.revealed s l k
  within_horizon s w N h := by
    obtain ⟨l,k,hp,hN⟩ := (J.mem_slice A s N w).mp h
    obtain ⟨hl,hlk,hs⟩ := J.valid _ _ _ _ hp
    have hh := (ha l k hl hlk N hN).2; omega
theorem derived_live (J : IntervalRecords G n) (A : Payload) (ha : InInterval A) (w : Ω) :
    (J.derived A ha).live w=(J.dates w).biUnion (fun s ↦ J.slice A s w) := by
  ext N; rw [GridRecords.mem_live,Finset.mem_biUnion]; constructor
  · rintro ⟨_,s,hN⟩
    obtain ⟨l,k,hp,_⟩ := (J.mem_slice A s N w).mp hN
    exact ⟨s,J.in_dates hp,hN⟩
  · rintro ⟨s,_,hN⟩
    obtain ⟨l,k,hp,h₁⟩ := (J.mem_slice A s N w).mp hN
    obtain ⟨hl,hlk,ht⟩ := J.valid _ _ _ _ hp
    obtain ⟨hb,hc⟩ := ha l k hl hlk N h₁
    exact ⟨⟨by omega,by omega⟩,s,hN⟩

theorem sum_derived (J : IntervalRecords G n) (A : Payload) (ha : InInterval A) (w : Ω)
    (hc : ∀ s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l)
    (F : ℕ → ℝ) :
    (∑ N∈(J.derived A ha).live w,F N) = ∑ s∈J.dates w,∑ N∈J.slice A s w,F N := by
  rw [J.derived_live]; apply sum_biUnion
  intro s _ t _ hst
  apply Finset.disjoint_left.mpr
  intro N hN hN'
  obtain ⟨l,k,hp,hN⟩ := (J.mem_slice ..).mp hN
  obtain ⟨l',k',hp',hN'⟩ := (J.mem_slice ..).mp hN'
  obtain ⟨hl,hlk,_⟩ := J.valid _ _ _ _ hp
  obtain ⟨hl',hlk',_⟩ := J.valid _ _ _ _ hp'
  obtain ⟨h₁,h₂⟩ := ha _ _ hl hlk _ hN
  obtain ⟨h₃,h₄⟩ := ha _ _ hl' hlk' _ hN'
  rcases lt_or_gt_of_ne hst with h|h
  · have := hc _ _ h _ _ _ _ hp hp'; omega
  · have := hc _ _ h _ _ _ _ hp' hp; omega

@[expose] def topPayload : Payload := fun _ k ↦ {k}
theorem top_in_interval : InInterval topPayload := by
  intro l k _ hlk N hh
  obtain rfl : N=k := Finset.mem_singleton.mp hh
  exact ⟨hlk,le_rfl⟩
theorem top_count (J : IntervalRecords G n) (w : Ω) : ((J.derived topPayload top_in_interval).live w).card≤(J.dates w).card := by
  rw [J.derived_live]
  have h := card_biUnion_le (s:=J.dates w) (t:=fun s ↦ J.slice topPayload s w)
  apply h.trans
  calc
    _ ≤ ∑ _∈J.dates w,1 := by
      apply sum_le_sum; intro s _
      cases e : J.pick s w with
      | none => simp [slice,e]
      | some p => obtain ⟨l,k⟩ := p; simp [slice,e,topPayload]
    _ = _ := by simp

@[expose] def childPayload (R : ℕ) : Payload := fun l k ↦ (range (lastExponent l k R)).image (physicalLag l R)
theorem child_in_interval {R : ℕ} (hR : 2≤R) : InInterval (childPayload R) := by
  intro l k hl hlk N hN
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hN
  exact integerGrid_bounds hl hlk hR (grid_mem_iff.mpr ⟨i,(mem_range.mp hi).le,rfl⟩)
theorem child_live (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (w : Ω) :
    (J.derived (childPayload R) (child_in_interval hR)).live w=J.children R w := by
  rw [J.derived_live]; rfl
theorem child_sub (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (w : Ω) :
    J.children R w⊆(J.grids R hR).live w := by
  intro N hN; obtain ⟨s,l,k,i,hp,hi,he⟩ := (J.mem_children R N w).mp hN
  exact J.live_at hR hp (grid_mem_iff.mpr ⟨i,hi.le,he⟩)
theorem child_donor_le {R l k N : ℕ} (hR : 2≤R) (hl : 0<l) (hlk : l≤k) (hN : N∈childPayload R l k) :
    N*R^2≤k := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hN
  rw [← physicalLag_succ]
  exact (integerGrid_bounds hl hlk hR (grid_mem_iff.mpr ⟨i+1,mem_range.mp hi,rfl⟩)).2
end LastIterate.Refinement.IntervalRecords
