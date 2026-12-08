module
public import LastIterate.Refinement.IntegerGrid
/-! Encode the progressively fixed interval endpoints (one optional pair
per calendar date), then construct all true grid records and bound their
random total number. -/
public section
namespace LastIterate.Refinement
open Set Finset Real MeasureTheory
open scoped BigOperators Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {G : Filtration ℕ mΩ}
structure IntervalRecords (G : Filtration ℕ mΩ) (n : ℕ) where
  pick : ℕ → Ω → Option (ℕ×ℕ)
  revealed : ∀ s l k,MeasurableSet[G s] {w | pick s w=some (l,k)}
  valid : ∀ s w l k,pick s w=some (l,k) → 0<l ∧ l≤k ∧ s+k≤n

namespace IntervalRecords
@[expose] def atDate (J : IntervalRecords G n) (R s : ℕ) (w : Ω) : Finset ℕ :=
  match J.pick s w with
  | none => ∅
  | some (l,k) => integerGrid l k R
theorem mem_atDate (J : IntervalRecords G n) (R s N : ℕ) (w : Ω) :
    N∈J.atDate R s w ↔ ∃ l k,J.pick s w=some (l,k) ∧ N∈integerGrid l k R := by
  cases hh : J.pick s w with
  | none => simp [atDate,hh]
  | some p => obtain ⟨l,k⟩ := p; simp [atDate,hh]
@[expose] noncomputable def grids (J : IntervalRecords G n) (R : ℕ) (hR : 2≤R) : GridRecords G n where
  grid := J.atDate R
  revealed s N := by
    have e : {w | N∈J.atDate R s w}=⋃ l,⋃ k,⋃ (_ : N∈integerGrid l k R),{w | J.pick s w=some (l,k)} := by
      ext w; simp only [mem_ofPred_eq,J.mem_atDate,mem_iUnion]; aesop
    rw [e]; exact .iUnion fun l ↦ .iUnion fun k ↦ .iUnion fun _ ↦ J.revealed s l k
  within_horizon s w N h := by
    obtain ⟨l,k,hp,hN⟩ := (J.mem_atDate R s N w).mp h
    obtain ⟨hl,hlk,hsk⟩ := J.valid _ _ _ _ hp
    have hn := (integerGrid_bounds hl hlk hR hN).2; omega
@[expose] noncomputable def dates (J : IntervalRecords G n) (w : Ω) : Finset ℕ :=
  (range (n+1)).filter (fun s ↦ (J.pick s w).isSome)
theorem in_dates (J : IntervalRecords G n) {w : Ω} {s l k : ℕ} (hp : J.pick s w=some (l,k)) : s∈J.dates w := by
  have hsk := (J.valid _ _ _ _ hp).2.2
  simp [dates,hp,show s<n+1 by omega]
theorem live_union (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (w : Ω) :
    (J.grids R hR).live w=(J.dates w).biUnion (fun s ↦ J.atDate R s w) := by
  ext N; rw [GridRecords.mem_live,Finset.mem_biUnion]; constructor
  · rintro ⟨_,s,hN⟩
    obtain ⟨l,k,hp,_⟩ := (J.mem_atDate R s N w).mp hN; exact ⟨s,J.in_dates hp,hN⟩
  · rintro ⟨s,_,hN⟩
    obtain ⟨l,k,hp,hh⟩ := (J.mem_atDate R s N w).mp hN
    obtain ⟨hl,hlk,hsk⟩ := J.valid _ _ _ _ hp
    obtain ⟨h₁,h₂⟩ := integerGrid_bounds hl hlk hR hh
    exact ⟨⟨by omega,by omega⟩,s,hN⟩

theorem live_separation (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (w : Ω)
    (hc : ∀ s t, s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l) :
    separated ((J.grids R hR).live w) := by
  rw [J.live_union hR]
  intro i hi j hj hij
  obtain ⟨s,_,hsi⟩ := mem_biUnion.mp hi; obtain ⟨t,_,htj⟩ := mem_biUnion.mp hj
  obtain ⟨l,k,hp,hh⟩ := (J.mem_atDate R s i w).mp hsi
  obtain ⟨l',k',hp',hh'⟩ := (J.mem_atDate R t j w).mp htj
  obtain ⟨hl,hlk,_⟩ := J.valid _ _ _ _ hp
  obtain ⟨hl',hlk',_⟩ := J.valid _ _ _ _ hp'
  obtain ⟨li,ik⟩ := integerGrid_bounds hl hlk hR hh
  obtain ⟨lj,jk⟩ := integerGrid_bounds hl' hlk' hR hh'
  rcases lt_trichotomy s t with hst|rfl|hts
  · have := hc _ _ hst _ _ _ _ hp hp'; omega
  · rw [hp] at hp'; simp only [Option.some.injEq,Prod.mk.injEq] at hp'
    obtain ⟨rfl,rfl⟩ := hp'
    exact integerGrid_separated hl hR _ hh _ hh' hij
  · have := hc _ _ hts _ _ _ _ hp' hp; omega

theorem live_count (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (w : Ω) {B L : ℝ}
    (hB : ((J.dates w).card:ℝ)≤B) (hL : 0≤L)
    (hspan : ∀ s l k,J.pick s w=some (l,k) → Real.log ((k:ℝ)/l)≤L) :
    (((J.grids R hR).live w).card:ℝ) ≤ B*(1+L/(2*Real.log R)) := by
  have hr : 0<Real.log (R:ℝ) := log_pos (by exact_mod_cast (show 1<R by omega))
  have hh s (hs : s∈J.dates w) : ((J.atDate R s w).card:ℝ)≤1+L/(2*Real.log R) := by
    cases e : J.pick s w with
    | none => simp [atDate,e]; positivity
    | some p =>
      obtain ⟨l,k⟩ := p
      obtain ⟨hl,hlk,_⟩ := J.valid _ _ _ _ e
      simpa only [atDate,e] using (integerGrid_count hl hlk hR).trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right (hspan s l k e) (by positivity)))
  rw [J.live_union hR]
  have h₁ := Finset.card_biUnion_le (s:=J.dates w) (t:=fun s ↦ J.atDate R s w)
  calc
    _ ≤ ∑ s∈J.dates w,((J.atDate R s w).card:ℝ) := by exact_mod_cast h₁
    _ ≤ ∑ _s∈J.dates w,(1+L/(2*Real.log R)) := sum_le_sum hh
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
end IntervalRecords
end LastIterate.Refinement
