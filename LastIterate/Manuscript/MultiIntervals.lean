module
public import LastIterate.Refinement.EnergyTuning

/-! The revised manuscript takes the union of ALL grids opened at the same
calendar date. The full union is retained for row and pair estimates.
For the envelope sum only, a same-date predecessor must be a singleton:
since the next selection occurs no earlier than n-l and k≤n-s, a selection
followed by another at s has l=k=n-s. Its endpoint increment is identically
zero, so deleting singleton intervals is exact, not an extra hypothesis. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Classical RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {G : Filtration ℕ mΩ}

structure MultiIntervals (G : Filtration ℕ mΩ) (n : ℕ) where
  picks : ℕ→Ω→Finset (ℕ×ℕ)
  revealed : ∀ s l k,MeasurableSet[G s] {w | (l,k)∈picks s w}
  valid : ∀ s w l k,(l,k)∈picks s w → 0<l ∧ l≤k ∧ s+k≤n
  earlier : ∀ w s t,s<t → ∀ l k a b,(l,k)∈picks s w → (a,b)∈picks t w → 2*b≤l
  same : ∀ w s l k a b,(l,k)∈picks s w → (a,b)∈picks s w → (l,k)≠(a,b) →
    (l=k ∧ 2*b≤l) ∨ (a=b ∧ 2*k≤a)

namespace MultiIntervals
variable (J : MultiIntervals G n)

theorem same_date_singleton {s n l k : ℕ} (hlk : l≤k) (horizon : s+k≤n)
    (hnext : n-l≤s) : l=k := by omega

@[expose] noncomputable def unionGrid (R : ℕ) (hR : 2≤R) : GridRecords G n where
  grid s w := (J.picks s w).biUnion (fun p ↦ integerGrid p.1 p.2 R)
  revealed s N := by
    have h : {w | N∈(J.picks s w).biUnion (fun p ↦ integerGrid p.1 p.2 R)}=
      ⋃ l,⋃ k,⋃ (_ : N∈integerGrid l k R),{w | (l,k)∈J.picks s w} := by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion]
      aesop
    rw [h]
    exact .iUnion fun l ↦ .iUnion fun k ↦ .iUnion fun _ ↦ J.revealed s l k
  within_horizon s w N hh := by
    obtain ⟨⟨l,k⟩,hp,hN⟩ := mem_biUnion.mp hh
    obtain ⟨hl,hlk,hs⟩ := J.valid s w l k hp
    have := (integerGrid_bounds hl hlk hR hN).2
    omega

theorem unionGrid_mem (R : ℕ) (hR : 2≤R) (s N : ℕ) (w : Ω) :
    N∈(J.unionGrid R hR).grid s w ↔ ∃ l k,(l,k)∈J.picks s w ∧ N∈integerGrid l k R := by
  change N∈(J.picks s w).biUnion (fun p ↦ integerGrid p.1 p.2 R) ↔ _
  constructor
  · rintro h
    obtain ⟨⟨l,k⟩,hp,hN⟩ := mem_biUnion.mp h
    exact ⟨l,k,hp,hN⟩
  · rintro ⟨l,k,hp,hN⟩
    exact mem_biUnion.mpr ⟨(l,k),hp,hN⟩

theorem union_separated {R : ℕ} (hR : 2≤R) (w : Ω) :
    separated ((J.unionGrid R hR).live w) := by
  intro i hi j hj hij
  obtain ⟨_,s,hs⟩ := ((J.unionGrid R hR).mem_live w i).mp hi
  obtain ⟨_,t,ht⟩ := ((J.unionGrid R hR).mem_live w j).mp hj
  obtain ⟨l,k,hp,hgi⟩ := (J.unionGrid_mem R hR s i w).mp hs
  obtain ⟨a,b,hp',hgj⟩ := (J.unionGrid_mem R hR t j w).mp ht
  obtain ⟨hl,hlk,_⟩ := J.valid s w l k hp
  obtain ⟨ha,hab,_⟩ := J.valid t w a b hp'
  obtain ⟨li,ik⟩ := integerGrid_bounds hl hlk hR hgi
  obtain ⟨aj,jb⟩ := integerGrid_bounds ha hab hR hgj
  rcases lt_trichotomy s t with hst|rfl|hts
  · have := J.earlier w s t hst l k a b hp hp'
    omega
  · by_cases he : (l,k)=(a,b)
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact integerGrid_separated hl hR _ hgi _ hgj hij
    · rcases J.same w s l k a b hp hp' he with h|h <;> omega
  · have := J.earlier w t s hts a b l k hp' hp
    omega

theorem union_live_eq {R : ℕ} (hR : 2≤R) (w : Ω) :
    (J.unionGrid R hR).live w=(Finset.range (n+1)).biUnion (fun s ↦ (J.unionGrid R hR).grid s w) := by
  ext N
  rw [GridRecords.mem_live,Finset.mem_biUnion]
  constructor
  · rintro ⟨_,s,hs⟩
    have hh := (J.unionGrid R hR).within_horizon s w N hs
    exact ⟨s,Finset.mem_range.mpr (by omega),hs⟩
  · rintro ⟨s,_,hs⟩
    obtain ⟨l,k,hp,hN⟩ := (J.unionGrid_mem R hR s N w).mp hs
    obtain ⟨hl,hlk,hsk⟩ := J.valid s w l k hp
    obtain ⟨h₁,h₂⟩ := integerGrid_bounds hl hlk hR hN
    exact ⟨⟨by omega,by omega⟩,s,hs⟩

theorem union_count {R : ℕ} (hR : 2≤R) (w : Ω) {B L : ℝ}
    (hB : ((∑ s∈Finset.range (n+1),(J.picks s w).card:ℕ):ℝ)≤B) (hL : 0≤L)
    (hspan : ∀ s l k,(l,k)∈J.picks s w → log ((k:ℝ)/l)≤L) :
    (((J.unionGrid R hR).live w).card:ℝ)≤B*(1+L/(2*log R)) := by
  have hr : 0<log (R:ℝ) := log_pos (by exact_mod_cast (show 1<R by omega))
  have hh s : ((((J.unionGrid R hR).grid s w).card):ℝ)≤
      ((J.picks s w).card:ℝ)*(1+L/(2*log R)) := by
    change (((J.picks s w).biUnion fun p ↦ integerGrid p.1 p.2 R).card:ℝ)≤_
    have hcard := Finset.card_biUnion_le (s:=J.picks s w) (t:=fun p ↦ integerGrid p.1 p.2 R)
    calc
      _ ≤ ∑ p∈J.picks s w,((integerGrid p.1 p.2 R).card:ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ _p∈J.picks s w,(1+L/(2*log R)) := by
        apply sum_le_sum
        rintro ⟨l,k⟩ hp
        obtain ⟨hl,hlk,_⟩ := J.valid s w l k hp
        exact (integerGrid_count hl hlk hR).trans
          (add_le_add le_rfl (div_le_div_of_nonneg_right (hspan s l k hp) (by positivity)))
      _ = _ := by simp [nsmul_eq_mul];ring
  rw [J.union_live_eq hR]
  have hc := Finset.card_biUnion_le (s:=Finset.range (n+1))
    (t:=fun s ↦ (J.unionGrid R hR).grid s w)
  calc
    _ ≤ ∑ s∈Finset.range (n+1),(((J.unionGrid R hR).grid s w).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ s∈Finset.range (n+1),(((J.picks s w).card:ℝ)*(1+L/(2*log R))) :=
      sum_le_sum (fun s _ ↦ hh s)
    _ = ((∑ s∈Finset.range (n+1),(J.picks s w).card:ℕ):ℝ)*(1+L/(2*log R)) := by
      rw [←Finset.sum_mul];push_cast;rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)

theorem unique_nontrivial {s : ℕ} {w : Ω} {l k a b : ℕ}
    (h : (l,k)∈J.picks s w) (h' : (a,b)∈J.picks s w) (hl : l<k) (ha : a<b) :
    (l,k)=(a,b) := by
  by_contra hn
  rcases J.same w s l k a b h h' hn with h|h <;> omega

noncomputable def chosen (s : ℕ) (w : Ω) : Option (ℕ×ℕ) :=
  if h : ∃ p∈J.picks s w,p.1<p.2 then some (Classical.choose h) else none

theorem chosen_iff (s l k : ℕ) (w : Ω) :
    J.chosen s w=some (l,k) ↔ (l,k)∈J.picks s w ∧ l<k := by
  unfold chosen
  by_cases h : ∃ p∈J.picks s w,p.1<p.2
  · rw [dite_eq_left h]
    have hs := Classical.choose_spec h
    constructor
    · intro he
      have he' := Option.some.inj he
      simpa only [he'] using hs
    · rintro ⟨hp,hl⟩
      cases hch : Classical.choose h with
      | mk a b =>
        rw [hch] at hs
        exact congrArg some (J.unique_nontrivial hs.1 hp hs.2 hl)
  · rw [dite_eq_right h]
    constructor
    · simp
    · rintro ⟨hp,hl⟩
      exact (h ⟨(l,k),hp,hl⟩).elim

noncomputable def positiveIntervals : IntervalRecords G n where
  pick := J.chosen
  revealed s l k := by
    have he : {w | J.chosen s w=some (l,k)}=
      {w | (l,k)∈J.picks s w}∩{_w : Ω | l<k} := by ext w;exact J.chosen_iff s l k w
    rw [he]
    exact (J.revealed s l k).inter (by by_cases h : l<k <;> simp [h])
  valid s w l k h := J.valid s w l k ((J.chosen_iff s l k w).mp h).1

theorem positive_pick (s l k : ℕ) (w : Ω) :
    J.positiveIntervals.pick s w=some (l,k) ↔ (l,k)∈J.picks s w ∧ l<k :=
  J.chosen_iff s l k w

theorem positive_count (w : Ω) :
    (J.positiveIntervals.dates w).card ≤ ∑ s∈Finset.range (n+1),(J.picks s w).card := by
  calc
    _ = ∑ _s∈J.positiveIntervals.dates w,1 := by simp
    _ ≤ ∑ s∈J.positiveIntervals.dates w,(J.picks s w).card := by
      apply sum_le_sum
      intro s hs
      have hh := (mem_filter.mp hs).2
      cases e : J.positiveIntervals.pick s w with
      | none => simp [e] at hh
      | some p =>
        obtain ⟨l,k⟩ := p
        exact Finset.card_pos.mpr ⟨(l,k),((J.positive_pick s l k w).mp e).1⟩
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)

theorem positive_live_subset {R : ℕ} (hR : 2≤R) (w : Ω) :
    (J.positiveIntervals.grids R hR).live w⊆(J.unionGrid R hR).live w := by
  intro N hN
  obtain ⟨hp,s,hs⟩ := ((J.positiveIntervals.grids R hR).mem_live w N).mp hN
  obtain ⟨l,k,hpick,hgrid⟩ := (J.positiveIntervals.mem_atDate R s N w).mp hs
  exact ((J.unionGrid R hR).mem_live w N).mpr
    ⟨hp,s,(J.unionGrid_mem R hR s N w).mpr ⟨l,k,((J.positive_pick s l k w).mp hpick).1,hgrid⟩⟩

@[expose] noncomputable def energy (h : ℕ→Ω→ℝ) (w : Ω) : ℝ :=
  ∑ s∈Finset.range (n+1),∑ p∈J.picks s w,(h p.1 w-h p.2 w)

theorem energy_eq (h : ℕ→Ω→ℝ) (w : Ω) :
    J.positiveIntervals.energy h w=J.energy h w := by
  unfold IntervalRecords.energy IntervalRecords.dates energy
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro s _
  change (if (J.chosen s w).isSome then J.positiveIntervals.energyAt h s w else 0)=_
  cases he : J.chosen s w with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    symm
    apply sum_eq_zero
    rintro ⟨l,k⟩ hp
    have hl := (J.valid s w l k hp).2.1
    have hEq : l=k := by
      by_contra hne
      have hh := (J.chosen_iff s l k w).mpr ⟨hp,lt_of_le_of_ne hl hne⟩
      rw [he] at hh
      contradiction
    simp [hEq]
  | some p =>
    obtain ⟨l,k⟩ := p
    have hp := (J.chosen_iff s l k w).mp he
    have hEnergy : J.positiveIntervals.energyAt h s w=h l w-h k w := by
      unfold IntervalRecords.energyAt
      change (match J.chosen s w with | none => 0 | some (a,b) => h a w-h b w)=_
      rw [he]
    simp only [Option.isSome_some,↓reduceIte,hEnergy]
    symm
    rw [sum_eq_single (l,k)]
    · rintro ⟨a,b⟩ ha hne
      have hab := (J.valid s w a b ha).2.1
      have hEq : a=b := by
        by_contra hneq
        exact hne (J.unique_nontrivial ha hp.1 (lt_of_le_of_ne hab hneq) hp.2)
      simp [hEq]
    · exact fun hh ↦ (hh hp.1).elim

end MultiIntervals

namespace IntervalRecords
variable (J : IntervalRecords G n)

/-! The actual crossing controller has at most one record per calendar
date. It is a special case of the full selected interval family, with
identical counts, grids and endpoint sum (including singleton records). -/
@[expose] noncomputable def singletonPicks (s : ℕ) (w : Ω) : Finset (ℕ×ℕ) :=
  match J.pick s w with
  | none => ∅
  | some p => {p}

theorem singleton_mem (s l k : ℕ) (w : Ω) :
    (l,k)∈J.singletonPicks s w ↔ J.pick s w=some (l,k) := by
  cases hp : J.pick s w with
  | none => simp [singletonPicks,hp]
  | some p => simp [singletonPicks,hp,eq_comm]

@[expose] noncomputable def asMulti
    (hsep : ∀ w s t,s<t → ∀ l k a b,J.pick s w=some (l,k) → J.pick t w=some (a,b) → 2*b≤l) :
    MultiIntervals G n where
  picks := J.singletonPicks
  revealed s l k := by
    have e : {w | (l,k)∈J.singletonPicks s w}={w | J.pick s w=some (l,k)} :=
      Set.ext fun w ↦ J.singleton_mem s l k w
    rw [e];exact J.revealed s l k
  valid s w l k hp := J.valid s w l k ((J.singleton_mem s l k w).mp hp)
  earlier w s t hst l k a b hp hq :=
    hsep w s t hst l k a b ((J.singleton_mem s l k w).mp hp) ((J.singleton_mem t a b w).mp hq)
  same w s l k a b hp hq hn := by
    have h₁ := (J.singleton_mem s l k w).mp hp
    have h₂ := (J.singleton_mem s a b w).mp hq
    exact (hn (Option.some.inj (h₁.symm.trans h₂))).elim

variable (hsep : ∀ w s t,s<t → ∀ l k a b,J.pick s w=some (l,k) → J.pick t w=some (a,b) → 2*b≤l)

theorem asMulti_count (w : Ω) :
    ∑ s∈Finset.range (n+1),((J.asMulti hsep).picks s w).card=(J.dates w).card := by
  symm
  rw [show (J.dates w).card=∑ _s∈J.dates w,1 by simp,dates,Finset.sum_filter]
  apply sum_congr rfl
  intro s _
  cases hp : J.pick s w <;> simp [asMulti,singletonPicks,hp]

theorem asMulti_energy (f : ℕ→Ω→ℝ) :
    (J.asMulti hsep).energy f=J.energy f := by
  funext w
  unfold MultiIntervals.energy IntervalRecords.energy IntervalRecords.dates
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro s _
  cases hp : J.pick s w with
  | none => simp [asMulti,singletonPicks,hp]
  | some p =>
    obtain ⟨l,k⟩ := p
    simp [asMulti,singletonPicks,hp,energyAt]

theorem asMulti_live {R : ℕ} (hR : 2≤R) (w : Ω) :
    ((J.asMulti hsep).unionGrid R hR).live w=(J.grids R hR).live w := by
  ext N
  rw [GridRecords.mem_live,GridRecords.mem_live]
  constructor <;> intro h
  · obtain ⟨hp,s,hs⟩ := h
    obtain ⟨l,k,hp',hgrid⟩ := ((J.asMulti hsep).unionGrid_mem R hR s N w).mp hs
    exact ⟨hp,s,(J.mem_atDate R s N w).mpr ⟨l,k,(J.singleton_mem s l k w).mp hp',hgrid⟩⟩
  · obtain ⟨hp,s,hs⟩ := h
    obtain ⟨l,k,hp',hgrid⟩ := (J.mem_atDate R s N w).mp hs
    exact ⟨hp,s,((J.asMulti hsep).unionGrid_mem R hR s N w).mpr
      ⟨l,k,(J.singleton_mem s l k w).mpr hp',hgrid⟩⟩

end IntervalRecords

/-- Consecutive selection requirements in the paper imply the pairwise
conditions in MultiIntervals, even when consecutive choices share a date. -/
theorem ordered_selection_pairs {n m : ℕ} (s l k : ℕ→ℕ)
    (hv : ∀ i<m,0<l i ∧ l i≤k i ∧ s i+k i≤n)
    (hn : ∀ i,i+1<m → n-l i≤s (i+1) ∧ 2*k (i+1)≤l i) :
    ∀ i j,i<j → j<m → s i≤s j ∧ n-l i≤s j ∧ 2*k j≤l i := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij hj
    have hnext := hn j hj
    have hvalid := hv j (by omega)
    have hm : s j≤s (j+1) := by omega
    by_cases he : i=j
    · subst i
      exact ⟨hm,hnext.1,hnext.2⟩
    · have hprior := ih (by omega) (by omega)
      exact ⟨hprior.1.trans hm,hprior.2.1.trans hm,by omega⟩

namespace MultiIntervals

noncomputable def fromSelections (m : Ω→ℕ) (s l k : ℕ→Ω→ℕ)
    (revealed : ∀ i t a b,MeasurableSet[G t] {w | i<m w ∧ s i w=t ∧ l i w=a ∧ k i w=b})
    (hv : ∀ w i,i<m w → 0<l i w ∧ l i w≤k i w ∧ s i w+k i w≤n)
    (hn : ∀ w i,i+1<m w → n-l i w≤s (i+1) w ∧ 2*k (i+1) w≤l i w) : MultiIntervals G n := by
  let p (t : ℕ) (w : Ω) := ((Finset.range (m w)).filter (fun i ↦ s i w=t)).image (fun i ↦ (l i w,k i w))
  have hm (w : Ω) (t a b : ℕ) :
      (a,b)∈p t w ↔ ∃ i,i<m w ∧ s i w=t ∧ l i w=a ∧ k i w=b := by
    simp only [p,Finset.mem_image,Finset.mem_filter,Finset.mem_range,Prod.mk.injEq]
    aesop
  have hh (w : Ω) := ordered_selection_pairs (fun i ↦ s i w) (fun i ↦ l i w) (fun i ↦ k i w) (hv w) (hn w)
  refine ⟨p,?_,?_,?_,?_⟩
  · intro t a b
    have he : {w | (a,b)∈p t w}=⋃ i,{w | i<m w ∧ s i w=t ∧ l i w=a ∧ k i w=b} := by
      ext w
      simpa only [mem_ofPred_eq,mem_iUnion] using hm w t a b
    rw [he]
    exact .iUnion fun i ↦ revealed i t a b
  · intro t w a b hp
    obtain ⟨i,hi,hs,hl,hk⟩ := (hm w t a b).mp hp
    simpa only [hs,hl,hk] using hv w i hi
  · intro w t u htu a b c d hp hq
    obtain ⟨i,hi,hs,hl,hk⟩ := (hm w t a b).mp hp
    obtain ⟨j,hj,hs',hl',hk'⟩ := (hm w u c d).mp hq
    have hij : i<j := by
      by_contra! h
      rcases lt_or_eq_of_le h with h|h
      · have h' := (hh w j i h hi).1
        omega
      · subst j;omega
    have h := (hh w i j hij hj).2.2
    omega
  · intro w t a b c d hp hq hne
    obtain ⟨i,hi,hs,hl,hk⟩ := (hm w t a b).mp hp
    obtain ⟨j,hj,hs',hl',hk'⟩ := (hm w t c d).mp hq
    rcases lt_trichotomy i j with hij|hij|hji
    · have h := hh w i j hij hj
      have hvalid := hv w i hi
      left;omega
    · subst j
      exact (hne (Prod.ext (by omega) (by omega))).elim
    · have h := hh w j i hji hi
      have hvalid := hv w j hj
      right;omega

end MultiIntervals
end LastIterate.Refinement
