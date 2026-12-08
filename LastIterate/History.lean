module

public import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Option

/-! The history consists of exactly the initial randomization and the past
samples. Independence is derived from a finite independent family and an
independent seed, not from pairwise independence. -/

public section
namespace LastIterate
open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Adjoining one σ-field independent of the whole experiment to a mutually
independent family preserves joint independence. -/
theorem iIndep_with_seed {ι : Type*} {m : ι → MeasurableSpace Ω}
    {seed : MeasurableSpace Ω} (hi : iIndep m P) (hseed : Indep seed (⨆ i, m i) P) :
    iIndep (fun o : Option ι ↦ o.elim seed m) P := by
  classical
  apply (iIndep_iff _ _).2
  intro s f hf
  let t := s.eraseNone
  let a := ⋂ i ∈ t, f (some i)
  have hmeas (i : ι) (hi' : i ∈ t) : MeasurableSet[m i] (f (some i)) :=
    hf (some i) (Finset.mem_eraseNone.mp hi')
  have ha : MeasurableSet[⨆ i, m i] a :=
    t.measurableSet_biInter fun i h ↦ (le_iSup m i) _ (hmeas i h)
  have hind : P a = ∏ i ∈ t, P (f (some i)) := hi.meas_biInter hmeas
  let r := t.map Function.Embedding.some
  have he : r = s.erase none := Finset.map_some_eraseNone s
  have hset : (⋂ i ∈ r, f i) = a := by
    ext x
    simp [r, a]
  have hprod : (∏ i ∈ r, P (f i)) = ∏ i ∈ t, P (f (some i)) := by simp [r]
  by_cases h : none ∈ s
  · have hr : none ∉ r := by simp [r]
    have hs : s = insert none r := by rw [he, Finset.insert_erase h]
    have hfac := (Indep_iff _ _ _).1 hseed (f none) a (hf none h) ha
    rw [hs, Finset.prod_insert hr, hprod, ← hind]
    convert hfac using 2
    ext x
    simp [← hset]
  · have hs : s = r := by rw [he, Finset.erase_eq_of_notMem h]
    rw [hs, hset, hprod]
    exact hind

/-- Old-iterate history, with zero-based sample indices. There is no
infinite i.i.d. continuation assumption: only the given n samples occur. -/
abbrev sampleHistory {n : ℕ} (seed : MeasurableSpace Ω)
    (m : Fin n → MeasurableSpace Ω) (t : ℕ) : MeasurableSpace Ω :=
  seed ⊔ ⨆ j : Fin n, ⨆ (_ : j.val < t), m j

theorem sampleHistory_le {n : ℕ} {seed : MeasurableSpace Ω} {m : Fin n → MeasurableSpace Ω}
    (hs : seed ≤ mΩ) (hm : ∀ j, m j ≤ mΩ) (t : ℕ) : sampleHistory seed m t ≤ mΩ :=
  sup_le hs (iSup_le fun j ↦ iSup_le fun _ ↦ hm j)

/-- The fresh sample is independent of the actual old-iterate history:
use disjoint blocks of the enlarged independent family. -/
theorem sampleHistory_indep {n : ℕ} {seed : MeasurableSpace Ω} {m : Fin n → MeasurableSpace Ω}
    (hs : seed ≤ mΩ) (hm : ∀ j, m j ≤ mΩ) (hi : iIndep m P)
    (hseed : Indep seed (⨆ j, m j) P) (t : Fin n) : Indep (sampleHistory seed m t.val) (m t) P := by
  let g : Option (Fin n) → MeasurableSpace Ω := fun o ↦ o.elim seed m
  let past : Set (Option (Fin n)) := {o | o.elim True (fun j ↦ j.val < t.val)}
  let fresh : Set (Option (Fin n)) := {some t}
  have hdis : Disjoint past fresh := by
    apply Set.disjoint_left.mpr
    intro o ho hf
    obtain rfl : o = some t := hf
    exact (Nat.lt_irrefl t.val) ho
  have hle (o : Option (Fin n)) : g o ≤ mΩ := by cases o with
    | none => exact hs
    | some i => exact hm i
  have hfamily : iIndep g P := iIndep_with_seed (mΩ := mΩ) hi hseed
  have hind := indep_iSup_of_disjoint hle hfamily hdis
  apply indep_of_indep_of_le hind
  · apply sup_le
    · exact le_iSup_of_le none (le_iSup_of_le (show none ∈ past from trivial) le_rfl)
    · apply iSup_le
      intro j
      apply iSup_le
      intro hj
      exact le_iSup_of_le (some j) (le_iSup_of_le (show some j ∈ past from hj) le_rfl)
  · exact le_iSup_of_le (some t) (le_iSup_of_le (Set.mem_singleton (some t)) le_rfl)

end LastIterate
