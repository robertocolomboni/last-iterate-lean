module
public import LastIterate.Refined.Controller
public import LastIterate.Refined.FirstOpening
public import LastIterate.Refined.Dates
public import LastIterate.Cross.StageHistory

/-! First crossings and the actual dyadic records, before passing to the
product space used for the independent lag bank. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Real Cross
variable {Ω : Type*} {m c n : ℕ}

def hits (τ : Fin m → Ω → ℕ) (c s : ℕ) : Set Ω := {w | s≤c ∧ ∃ i,τ i w=s}

theorem hits_measurable {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (τ : Fin m → Ω → ℕ)
    (hτ : ∀ i,IsStoppingTime ℱ (fun w ↦ (τ i w:WithTop ℕ))) (c s : ℕ) :
    MeasurableSet[ℱ s] (hits τ c s) := by
  by_cases hs : s≤c
  · have he : hits τ c s=⋃ i,{w | τ i w=s} := by ext w; simp [hits,hs]
    rw [he]
    exact MeasurableSet.iUnion (fun i ↦ by simpa using (hτ i).measurableSet_eq_of_countable s)
  · have he : hits τ c s=∅ := by ext w;simp [hits,hs]
    rw [he];exact @MeasurableSet.empty Ω (ℱ s)

def firstCell (τ : Fin m → Ω → ℕ) (i₀ : Fin m) (good : ℕ → Set Ω) (s : ℕ) : Set Ω :=
  {w | τ i₀ w=s} ∩ good s

theorem opening_in_first {τ : Fin m → Ω → ℕ} {i₀ : Fin m} {good : ℕ → Set Ω} {close : ℕ → ℕ}
    (hfirst : ∀ i w,τ i₀ w≤τ i w) {s : ℕ} (hs : s≤n) {w : Ω}
    (hw : w∈opening n (hits τ c) good close s) :
    w∈⋃ j : Fin (c+1),firstCell τ i₀ good j.val := by
  obtain ⟨u,_,ho,hprec⟩ := opening_has_first hs hw
  obtain ⟨huc,⟨i,hit⟩⟩ := ho.2.1
  obtain hv | hv := (hit ▸ hfirst i w : τ i₀ w≤u).lt_or_eq
  · exact False.elim ((hprec _ hv) ⟨hv.le.trans huc,i₀,rfl⟩)
  · exact mem_iUnion.mpr ⟨⟨u,by omega⟩,hv,ho.2.2⟩

theorem firstCell_opening {τ : Fin m → Ω → ℕ} {i₀ : Fin m} {good : ℕ → Set Ω} {close : ℕ → ℕ}
    (hfirst : ∀ i w,τ i₀ w≤τ i w) {s : ℕ} (hs : s≤c) {w : Ω}
    (hw : w∈firstCell τ i₀ good s) : w∈opening n (hits τ c) good close s := by
  have hn j (hj : j<s) : w∉hits τ c j := by
    rintro ⟨_,i,he⟩
    have hh := hfirst i w
    rw [he,hw.1] at hh;omega
  exact ⟨gate_of_no_earlier (n := n) (close := close) (good := good) hn ▸ Nat.zero_le _,⟨hs,i₀,hw.1⟩,hw.2⟩

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}

theorem hits_records_count (τ : Fin m → Ω → ℕ) (c n : ℕ) (good : ℕ → Set Ω)
    (close l k : ℕ → ℕ) (hh : ∀s,MeasurableSet[ℱ s] (hits τ c s)) (hg : ∀s,MeasurableSet[ℱ s] (good s))
    (hr : ∀s w,w∈hits τ c s → w∈good s → 0<l s ∧ l s≤k s ∧ s+k s≤n) (w : Ω) :
    ((openingRecords ℱ n (hits τ c) good close l k hh hg hr).dates w).card≤m := by
  classical
  let J := openingRecords ℱ n (hits τ c) good close l k hh hg hr
  have hsub : J.dates w⊆Finset.univ.image (fun i ↦ τ i w) := by
    intro s hs
    have ho : w∈opening n (hits τ c) good close s := by
      by_contra hn
      simp [J,Refinement.IntervalRecords.dates,openingRecords,hn] at hs
    obtain ⟨i,he⟩ := ho.2.1.2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩
  exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_image_le (f := fun i ↦ τ i w) (s := Finset.univ))

noncomputable def stopJ (n : ℕ) (L : ℝ) (s : ℕ) := upperLag (n-s) L
noncomputable def stopT (n Q r : ℕ) (L : ℝ) (s : ℕ) := lowerLag (stopJ n L s) Q r

theorem stop_room {Q r s : ℕ} {L : ℝ} (hQ : 0<Q) (hL : 1≤L) (hk : cutoff n Q r L<n)
    (hs : s≤n-cutoff n Q r L) :
    let J := stopJ n L s
    let t := stopT n Q r L s
    0<t ∧ t≤J ∧ 2*J≤n-s ∧ s≤n-J ∧ s≤n-t ∧
      (∀ b : Fin r, 2*(t*Q^b.val)≤J) ∧ J≤span Q r*t ∧
      log ((n-s:ℕ)/(J:ℝ))≤log 4+6*log (1+L) := by
  obtain ⟨ht,hspan,_,hhalf,hJT,hlog,_,_⟩ := dyadic_room hQ hL hk (show cutoff n Q r L≤n-s by omega)
  intro J t
  change 0<t at ht
  change 2*t*Q^(r-1)≤J at hspan
  change 2*J≤n-s at hhalf
  have hj := Nat.le_mul_of_pos_right (2*t) (pow_pos hQ (r-1))
  refine ⟨ht,by omega,hhalf,by omega,by omega,?_,hJT,hlog⟩
  intro b
  have he := Nat.pow_le_pow_right hQ (show b.val≤r-1 by omega)
  simpa only [mul_assoc] using (Nat.mul_le_mul_left (2*t) he).trans hspan

theorem stop_separation {Q r s v : ℕ} {L : ℝ} {τ : Fin m → Ω → ℕ} {good : ℕ → Set Ω}
    (hQ : 0<Q) (hL : 1≤L) (hk : cutoff n Q r L<n) {w : Ω} (hlt : s<v)
    (hs : w∈opening n (hits τ (n-cutoff n Q r L)) good (fun a ↦ n-stopT n Q r L a) s)
    (hv : w∈opening n (hits τ (n-cutoff n Q r L)) good (fun a ↦ n-stopT n Q r L a) v) :
    n-stopT n Q r L s<v ∧ 2*stopJ n L v≤stopT n Q r L s := by
  have h := opening_separated hs hv hlt
  have hh := (stop_room hQ hL hk hv.2.1.1).2.2.1
  change n-stopT n Q r L s<v at h
  omega

end LastIterate.Refined
