module
public import LastIterate.Refinement.Energy
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement
open scoped BigOperators Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {G : Filtration ℕ mΩ}

@[expose] noncomputable def single {s l k : ℕ} (hl : 0<l) (hlk : l≤k) (hs : s+k≤n)
    (E : Set Ω) (hE : MeasurableSet[G s] E) : IntervalRecords G n where
  pick t w := if t=s ∧ w∈E then some (l,k) else none
  revealed t a b := by
    by_cases h : t=s ∧ l=a ∧ k=b
    · obtain ⟨rfl,rfl,rfl⟩ := h; simpa using hE
    · have he : {w : Ω | (if t=s ∧ w∈E then some (l,k) else none)=some (a,b)}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr; intro w hh
        change (if t=s ∧ w∈E then some (l,k) else none)=some (a,b) at hh
        split_ifs at hh with h'
        exact h ⟨h'.1,Prod.mk.inj (Option.some.inj hh)⟩
      rw [he]; exact @MeasurableSet.empty Ω (G t)
  valid t w a b hh := by
    split_ifs at hh with ht
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hh)
      rw [ht.1]; exact ⟨hl,hlk,hs⟩

theorem single_pick {s l k : ℕ} (hl : 0<l) (hlk : l≤k) (hs : s+k≤n)
    (E : Set Ω) (hE : MeasurableSet[G s] E) (t a b : ℕ) (w : Ω) :
    (single hl hlk hs E hE).pick t w=some (a,b) ↔ t=s ∧ w∈E ∧ l=a ∧ k=b := by
  simp only [single]; split_ifs <;> simp_all
theorem single_dates {s l k : ℕ} (hl : 0<l) (hlk : l≤k) (hs : s+k≤n)
    (E : Set Ω) (hE : MeasurableSet[G s] E) (w : Ω) :
    (single hl hlk hs E hE).dates w=if w∈E then {s} else ∅ := by
  ext t; by_cases hw : w∈E <;> by_cases ht : t=s <;> simp [IntervalRecords.dates,single,hw,ht,show s<n+1 by omega]
theorem single_energy {s l k : ℕ} (hl : 0<l) (hlk : l≤k) (hs : s+k≤n)
    (E : Set Ω) (hE : MeasurableSet[G s] E) (h : ℕ → Ω → ℝ) :
    (single hl hlk hs E hE).energy h=E.indicator (fun w ↦ h l w-h k w) := by
  ext w; simp only [IntervalRecords.energy,single_dates]
  by_cases hw : w∈E <;> simp [hw,IntervalRecords.energyAt,single]

theorem single_count {s l k R : ℕ} (hl : 0<l) (hlk : l≤k) (hs : s+k≤n) (hR : 2≤R)
    (E : Set Ω) (hE : MeasurableSet[G s] E) (w : Ω) {T : ℝ} (hT : log ((k:ℝ)/l)≤T) :
    (((single hl hlk hs E hE).grids R hR).live w).card≤⌊1+T/(2*log R)⌋₊ := by
  let J := single hl hlk hs E hE
  have hlog : 0≤log ((k:ℝ)/l) := log_nonneg ((one_le_div (Nat.cast_pos.mpr hl)).mpr (Nat.cast_le.mpr hlk))
  have hd : ((J.dates w).card:ℝ)≤1 := by
    rw [show J.dates w=_ from single_dates ..]; split_ifs <;> simp
  have hh s' l' k' (he : J.pick s' w=some (l',k')) : log ((k':ℝ)/l')≤T := by
    obtain ⟨_,_,rfl,rfl⟩ := (single_pick hl hlk hs E hE s' l' k' w).mp he; exact hT
  apply Nat.le_floor
  simpa only [one_mul] using J.live_count hR w hd (hlog.trans hT) hh
end LastIterate.Spectral
