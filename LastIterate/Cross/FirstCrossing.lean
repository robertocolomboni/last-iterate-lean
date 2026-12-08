module

public import LastIterate.Levels.Steep
public import LastIterate.Levels.Outer

/-! The true first crossing by a deterministic deadline, with the extra
date c+1 denoting an absent crossing. Its past is measurable even when
the algorithm would reject a comparison after seeing the current slope. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory

variable {Ω : Type*}

theorem crossing_exists (V : ℕ → Ω → ℝ) (c : ℕ) (h : ℝ) (w : Ω) :
    ∃ s, s=c+1 ∨ (s≤c ∧ h≤V s w) := ⟨c+1,Or.inl rfl⟩

@[expose] noncomputable def firstCross (V : ℕ → Ω → ℝ) (c : ℕ) (h : ℝ) (w : Ω) : ℕ :=
  open Classical in Nat.find (crossing_exists V c h w)

theorem firstCross_spec (V : ℕ → Ω → ℝ) (c : ℕ) (h : ℝ) (w : Ω) :
    firstCross V c h w=c+1 ∨ (firstCross V c h w≤c ∧ h≤V (firstCross V c h w) w) := by
  classical
  exact Nat.find_spec (crossing_exists V c h w)

theorem firstCross_le {V : ℕ → Ω → ℝ} {c s : ℕ} {h : ℝ} {w : Ω}
    (hs : s=c+1 ∨ (s≤c ∧ h≤V s w)) : firstCross V c h w≤s := by
  classical
  exact Nat.find_min' (crossing_exists V c h w) hs

theorem firstCross_le_iff (V : ℕ → Ω → ℝ) (c t : ℕ) (h : ℝ) (w : Ω) :
    firstCross V c h w≤t ↔ c+1≤t ∨ ∃ s≤min c t, h≤V s w := by
  constructor
  · intro ht
    rcases firstCross_spec V c h w with he | ⟨hc,hv⟩
    · exact Or.inl (he ▸ ht)
    · exact Or.inr ⟨_,le_min hc ht,hv⟩
  · rintro (ht|⟨s,hs,hv⟩)
    · exact (firstCross_le (Or.inl rfl)).trans ht
    · exact (firstCross_le (Or.inr ⟨hs.trans (min_le_left ..),hv⟩)).trans (hs.trans (min_le_right ..))

theorem firstCross_stopping {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (V : ℕ → Ω → ℝ)
    (c : ℕ) (hv : ∀ s≤c,Measurable[ℱ s] (V s)) (h : ℝ) :
    IsStoppingTime ℱ (fun w ↦ (firstCross V c h w : WithTop ℕ)) := by
  intro t
  change MeasurableSet[ℱ t] {w | (firstCross V c h w : WithTop ℕ)≤(t:WithTop ℕ)}
  have hsets : {w | (firstCross V c h w : WithTop ℕ)≤(t:WithTop ℕ)}={w | firstCross V c h w≤t} := by
    ext w
    change ((firstCross V c h w : WithTop ℕ)≤(t:WithTop ℕ)) ↔ _
    exact_mod_cast Iff.rfl
  rw [hsets]
  by_cases ht : c+1≤t
  · rw [show {w | firstCross V c h w≤t}=univ from eq_univ_of_forall fun w ↦
      (firstCross_le_iff ..).mpr (Or.inl ht)]
    exact MeasurableSet.univ
  · have he : {w | firstCross V c h w≤t} = ⋃ s : Fin (min c t+1), (V s ⁻¹' Ici h) := by
      ext w
      constructor
      · intro hw
        obtain ⟨s,hs,hh⟩ := ((firstCross_le_iff ..).mp hw).resolve_left ht
        exact mem_iUnion.mpr ⟨⟨s,by omega⟩,hh⟩
      · intro hw
        obtain ⟨s,hs⟩ := mem_iUnion.mp hw
        exact (firstCross_le_iff ..).mpr (Or.inr ⟨s,Nat.le_of_lt_succ s.2,hs⟩)
    rw [he]
    exact MeasurableSet.iUnion fun s ↦ ℱ.mono ((Nat.le_of_lt_succ s.2).trans (min_le_right ..)) _
      (hv s ((Nat.le_of_lt_succ s.2).trans (min_le_left ..)) measurableSet_Ici)

theorem firstCross_before {V : ℕ → Ω → ℝ} {c s : ℕ} {h : ℝ} {w : Ω}
    (hs : s<firstCross V c h w) : V s w<h := by
  have hc : firstCross V c h w≤c+1 := firstCross_le (Or.inl rfl)
  exact lt_of_not_ge fun hh ↦ (not_lt_of_ge (firstCross_le (Or.inr ⟨by omega,hh⟩))) hs

theorem firstCross_visit {V : ℕ → Ω → ℝ} {c : ℕ} {h : ℝ} {w : Ω}
    (hstart : V 0 w<h) (hj : ∀ s<c, |V (s+1) w-V s w|≤2) (hc : firstCross V c h w≤c) :
    V (firstCross V c h w) w∈Icc h (h+2) := by
  let s := firstCross V c h w
  have hv : h≤V s w := ((firstCross_spec ..).resolve_left (by omega)).2
  have hs : 0<s := by by_contra! h';rw [show s=0 by omega] at hv;linarith
  have hp := firstCross_before (show s-1<s by omega)
  have hj' := hj (s-1) (by dsimp only [s] at *;omega)
  rw [Nat.sub_add_cancel hs] at hj'
  exact ⟨hv,by linarith only [hp,(abs_le.mp hj').2]⟩

theorem firstCross_mono {V : ℕ → Ω → ℝ} {c : ℕ} {h H : ℝ} (hh : h≤H) (w : Ω) :
    firstCross V c h w≤firstCross V c H w := by
  apply firstCross_le
  exact (firstCross_spec V c H w).imp_right (fun ⟨hc, hv⟩ ↦ ⟨hc,hh.trans hv⟩)

/-- No higher first crossing may be skipped, including on the closing
date, if the successful interval has the stated variation. -/
theorem firstCross_after_interval {V : ℕ → Ω → ℝ} {c e : ℕ} {h H v : ℝ} {w : Ω}
    (he : e≤c) (hgap : h+2+v<H) (hv : 0≤v)
    (hc : V (firstCross V c h w) w≤h+2)
    (hm : ∀ t,firstCross V c h w≤t → t≤e → |V t w-V (firstCross V c h w) w|≤v) :
    e<firstCross V c H w := by
  by_contra! hh
  have hH := (firstCross_spec V c H w).resolve_left (by omega)
  have hm' := hm _ (firstCross_mono (by linarith only [hgap,hv]) w) hh
  linarith only [hH.2,hc,(abs_le.mp hm').2,hgap]

end LastIterate.Cross
