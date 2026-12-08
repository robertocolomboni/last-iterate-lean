module
public import LastIterate.Cross.FirstCrossing
public import LastIterate.Refinement.IntervalRecords

/-! The refined protocol revisits the next ordinary first crossing strictly
AFTER the previous close. Starts are irrevocable and independent of any
later acceptance decision. The state is a calendar date, not a bank draw. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory
variable {Ω : Type*}

noncomputable def gate (n : ℕ) (hit good : ℕ → Set Ω) (close : ℕ → ℕ) : ℕ → Ω → ℕ
  | 0,_ => 0
  | s+1,w => open Classical in
    if gate n hit good close s w≤s ∧ w∈hit s then
      if w∈good s then max (s+1) (close s+1) else max (s+1) (n+1)
    else gate n hit good close s w

noncomputable def opening (n : ℕ) (hit good : ℕ → Set Ω) (close : ℕ → ℕ) (s : ℕ) : Set Ω :=
  {w | gate n hit good close s w≤s ∧ w∈hit s ∧ w∈good s}

section
variable {n : ℕ} {hit good : ℕ → Set Ω} {close : ℕ → ℕ} {w : Ω}

theorem gate_mono : Monotone (fun s ↦ gate n hit good close s w) := by
  apply monotone_nat_of_le_succ
  intro s
  rw [gate]
  split_ifs with h
  · exact h.1.trans (Nat.le_max_left .. |>.trans' (Nat.le_succ _))
  · exact h.1.trans (Nat.le_max_left .. |>.trans' (Nat.le_succ _))
  · rfl

theorem opening_separated {s v : ℕ} (hs : w∈opening n hit good close s)
    (hv : w∈opening n hit good close v) (h : s<v) : close s<v := by
  have h₀ : gate n hit good close (s+1) w=max (s+1) (close s+1) := by
    simp only [gate,hs.1,hs.2.1,hs.2.2,and_self,ite_true]
  have h₁ := gate_mono (w := w) (hit := hit) (good := good) (close := close) (n := n) (show s+1≤v by omega)
  change gate n hit good close (s+1) w≤gate n hit good close v w at h₁
  rw [h₀] at h₁
  have h₂ := hv.1
  omega

theorem gate_of_no_earlier {s : ℕ} (hn : ∀v<s,w∉hit v) : gate n hit good close s w=0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [gate]
    simp only [hn s (by omega),and_false,ite_false]
    exact ih (fun v hv ↦ hn v (by omega))

/-- On paths where every first crossing by the deadline is admissible,
each one belongs to an interval actually opened (including its endpoints).
This is unaffected by a large variation or a rejection after the start. -/
theorem covered_by_opening {s : ℕ} (hs : w∈hit s) (hg : ∀v≤s,w∈hit v→w∈good v) :
    ∃ u≤s,w∈opening n hit good close u ∧ s≤max u (close u) := by
  have hblock (j : ℕ) (hj : j≤s) :
      gate n hit good close j w≤s ∨ ∃ u<j,w∈opening n hit good close u ∧ s≤close u := by
    induction j with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ j ih =>
      rcases ih (by omega) with hh|⟨u,hu,ho,hc⟩
      · by_cases hrun : gate n hit good close j w≤j ∧ w∈hit j
        · have hjg := hg j (by omega) hrun.2
          rw [gate,ite_eq_left hrun,ite_eq_left hjg]
          by_cases hcl : close j<s
          · exact Or.inl (max_le hj (by omega))
          · exact Or.inr ⟨j,by omega,⟨hrun.1,hrun.2,hjg⟩,by omega⟩
        · rw [gate,ite_eq_right hrun]
          exact Or.inl hh
      · exact Or.inr ⟨u,by omega,ho,hc⟩
  rcases hblock s le_rfl with h | ⟨u,hu,ho,hc⟩
  · exact ⟨s,le_rfl,⟨h,hs,hg s le_rfl hs⟩,le_max_left ..⟩
  · exact ⟨u,hu.le,ho,hc.trans (le_max_right ..)⟩

/-- Every genuine start descends from an admissible *first* crossing.
A failure of the first slope/early test halts all further starts. -/
theorem opening_has_first {s : ℕ} (hsn : s≤n) (hs : w∈opening n hit good close s) :
    ∃ u≤s,w∈opening n hit good close u ∧ ∀j<u,w∉hit j := by
  classical
  have h : ∃u,w∈hit u := ⟨s,hs.2.1⟩
  let u := Nat.find h
  have hu : w∈hit u := Nat.find_spec h
  have hus : u≤s := Nat.find_min' h hs.2.1
  have hp : ∀ j<u,w∉hit j := fun _ hj ↦ Nat.find_min h hj
  have hz := gate_of_no_earlier (n := n) (good := good) (close := close) hp
  refine ⟨u,hus,⟨hz ▸ Nat.zero_le _,hu,?_⟩,hp⟩
  by_contra hf
  have h₀ : gate n hit good close (u+1) w=max (u+1) (n+1) := by
    rw [gate,ite_eq_left ⟨hz ▸ Nat.zero_le _,hu⟩,ite_eq_right hf]
  have hlt : u<s := lt_of_le_of_ne hus (fun he ↦ hf (he ▸ hs.2.2))
  have h₁ := gate_mono (w := w) (hit := hit) (good := good) (close := close) (n := n) (show u+1≤s by omega)
  change gate n hit good close (u+1) w≤gate n hit good close s w at h₁
  rw [h₀] at h₁
  have := hs.1
  omega
end

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {hit good : ℕ → Set Ω}
    {n : ℕ} {close : ℕ → ℕ}

theorem gate_measurable (hh : ∀s,MeasurableSet[ℱ s] (hit s)) (hg : ∀s,MeasurableSet[ℱ s] (good s)) (s : ℕ) :
    Measurable[ℱ s] (gate n hit good close s) := by
  classical
  induction s with
  | zero => exact measurable_const
  | succ s ih =>
    apply Measurable.mono _ (ℱ.mono (Nat.le_succ s)) le_rfl
    let _ := ℱ s
    exact Measurable.ite ((measurableSet_le ih measurable_const).inter (hh s))
      (Measurable.ite (hg s) measurable_const measurable_const) ih

theorem opening_measurable (hh : ∀s,MeasurableSet[ℱ s] (hit s)) (hg : ∀s,MeasurableSet[ℱ s] (good s)) (s : ℕ) :
    MeasurableSet[ℱ s] (opening n hit good close s) :=
  (measurableSet_le (gate_measurable hh hg s) measurable_const).inter ((hh s).inter (hg s))

/-- The energy grid is fixed on opening, with no bank coordinate or
acceptance flag in the definition. -/
noncomputable def openingRecords (ℱ : Filtration ℕ mΩ) (n : ℕ) (hit good : ℕ → Set Ω)
    (close l k : ℕ → ℕ) (hh : ∀s,MeasurableSet[ℱ s] (hit s)) (hg : ∀s,MeasurableSet[ℱ s] (good s))
    (hroom : ∀s w,w∈hit s → w∈good s → 0<l s ∧ l s≤k s ∧ s+k s≤n) : Refinement.IntervalRecords ℱ n where
  pick s w := open Classical in if w∈opening n hit good close s then some (l s,k s) else none
  revealed s a b := by
    classical
    by_cases he : (l s,k s)=(a,b)
    · have hset : {w | (if w∈opening n hit good close s then some (l s,k s) else none)=some (a,b)}
          =opening n hit good close s := by ext w;by_cases hw : w∈opening n hit good close s <;> simp [hw,he]
      rw [hset];exact opening_measurable hh hg s
    · have hset : {w | (if w∈opening n hit good close s then some (l s,k s) else none)=some (a,b)}
          =∅ := by ext w;simp [he]
      rw [hset];exact @MeasurableSet.empty Ω (ℱ s)
  valid s w a b hp := by
    classical
    split_ifs at hp with ho
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      exact hroom s w ho.2.1 ho.2.2

end LastIterate.Refined
