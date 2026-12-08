module

public import LastIterate.Schedules.Walk
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.Positivity

/-! Seed-measurable scales and the single short block chosen in expectation
(4253–4278). Index i is the update from W_i to W_(i+1), so [a,b)
is precisely the manuscript's set of dates (a,b]. -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory
open scoped BigOperators
variable {n : ℕ}

noncomputable abbrev tail (γ : ℕ → ℝ) (n t : ℕ) := ∑ i ∈ Finset.Ico t n, γ i
theorem tail_add (γ : ℕ → ℝ) {a b n : ℕ} (hab : a≤b) (hbn : b≤n) :
    (∑ i ∈ Finset.Ico a b, γ i) + tail γ n b = tail γ n a := Finset.sum_Ico_consecutive γ hab hbn
theorem tail_antitone (γ : ℕ → ℝ) (hγ : ∀ i,0≤γ i) (n : ℕ) : Antitone (tail γ n) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Ico.mpr ⟨hab.trans (Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2⟩)
  exact fun i _ _ ↦ hγ i

private theorem below_exists (γ : ℕ → ℝ) (n : ℕ) (u : ℝ) (hu : 0≤u) : ∃ t, tail γ n t ≤ u :=
  ⟨n,by simpa [tail] using hu⟩
noncomputable def firstBelow (γ : ℕ → ℝ) (n : ℕ) (u : ℝ) (hu : 0≤u) :=
  Nat.find (below_exists γ n u hu)
theorem below_le (γ : ℕ → ℝ) (n : ℕ) (u : ℝ) (hu : 0≤u) : firstBelow γ n u hu ≤ n :=
  Nat.find_min' _ (by simpa [tail] using hu : tail γ n n ≤ u)
theorem below_spec (γ : ℕ → ℝ) (n : ℕ) (u : ℝ) (hu : 0≤u) : tail γ n (firstBelow γ n u hu) ≤ u :=
  Nat.find_spec (below_exists γ n u hu)
theorem below_anti (γ : ℕ → ℝ) (n : ℕ) {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (h : u≤v) :
    firstBelow γ n v hv ≤ firstBelow γ n u hu := Nat.find_min' _ ((below_spec ..).trans h)
theorem below_overshoot (γ : ℕ → ℝ) (hγ : ∀ i,γ i≤1) {u : ℝ} (hu : 0≤u) (h : u < tail γ n 0) :
    u-1 < tail γ n (firstBelow γ n u hu) := by
  let t := firstBelow γ n u hu
  have hpos : 0<t := by
    by_contra! hh
    have ht : firstBelow γ n u hu = 0 := Nat.eq_zero_of_le_zero hh
    simpa [ht,not_le.mpr h] using below_spec γ n u hu
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlt : i < t := by omega
  have hprev : u < tail γ n i := lt_of_not_ge (Nat.find_min (below_exists γ n u hu) hlt)
  have ht := tail_add γ (show i≤t by omega) (below_le γ n u hu)
  rw [hi] at ht
  simp at ht
  change u-1 < tail γ n t
  rw [hi]; linarith only [hprev,ht,hγ i]

noncomputable abbrev left (γ : ℕ → ℝ) (n : ℕ) (r : ℝ) (hr : 0<r) := firstBelow γ n (6/r) (by positivity)
noncomputable abbrev right (γ : ℕ → ℝ) (n : ℕ) (r : ℝ) (hr : 0<r) := firstBelow γ n (1/(16*r)) (by positivity)
noncomputable abbrev block (γ : ℕ → ℝ) (n : ℕ) (r : ℝ) (hr : 0<r) := Finset.Ico (left γ n r hr) (right γ n r hr)
theorem block_bounds (γ : ℕ → ℝ) (hγ : ∀ i,γ i≤1) {r : ℝ} (hr : 0<r) (hr' : r≤1/4)
    (h : 6/r < tail γ n 0) :
    left γ n r hr ≤ right γ n r hr ∧ right γ n r hr ≤ n ∧
    5 ≤ r*(∑ i ∈ block γ n r hr, γ i) ∧ r*tail γ n (right γ n r hr) ≤ 1/16 := by
  have horder : 1/(16*r) ≤ 6/r := by field_simp; linarith
  have hab := below_anti γ n (by positivity) (by positivity) horder
  have hb := below_le γ n (1/(16*r)) (by positivity)
  have hmass := tail_add γ hab hb
  have hstart := below_overshoot γ hγ (by positivity) h
  have hend := below_spec γ n (1/(16*r)) (by positivity)
  have h1 := mul_lt_mul_of_pos_left hstart hr
  have h2 := mul_le_mul_of_nonneg_left hend hr.le
  have hc : r*(6/r-1) = 6-r := by field_simp
  have hc' : r*(1/(16*r)) = 1/16 := by field_simp
  rw [hc] at h1
  rw [hc'] at h2
  refine ⟨hab,hb,?_,h2⟩
  change 5 ≤ r*∑ i ∈ Finset.Ico _ _, γ i
  nlinarith only [h1,h2,congrArg (r*·) hmass,hr']

theorem separated_blocks (γ : ℕ → ℝ) (n : ℕ) {r q : ℝ} (hr : 0<r) (hq : 0<q) (hsep : 96*q≤r) :
    Disjoint (block γ n q hq) (block γ n r hr) := by
  have ht : 6/r ≤ 1/(16*q) := by apply (div_le_div_iff₀ hr (by positivity)).mpr; linarith
  have h := below_anti γ n (by positivity) (by positivity) ht
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have h1 := (Finset.mem_Ico.mp hi).2
  have h2 := (Finset.mem_Ico.mp hj).1
  exact (not_lt_of_ge (h.trans h2)) h1

theorem length_budget {J : ℕ} (γ : ℕ → ℝ) (n : ℕ) (r : Fin J → ℝ) (hr : ∀ j,0<r j)
    (hsep : ∀ i j, i<j → 96*r j ≤ r i) :
    (∑ j, (block γ n (r j) (hr j)).card) ≤ n := by
  let B (j : Fin J) := block γ n (r j) (hr j)
  have hp : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint B := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact (separated_blocks γ n (hr i) (hr j) (hsep i j h)).symm
    · exact separated_blocks γ n (hr j) (hr i) (hsep j i h)
  have hsub : Finset.univ.biUnion B ⊆ Finset.range n := by
    intro i hi
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (below_le γ n _ _))
  have hh := Finset.card_le_card hsub
  rw [Finset.card_biUnion hp,Finset.card_range] at hh
  exact hh

section Seed
variable {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (γ : U → ℕ → ℝ) (hγ : ∀ i, Measurable (fun u ↦ γ u i))

include hγ in
theorem tail_meas (n t : ℕ) : Measurable (fun u ↦ tail (γ u) n t) :=
  (Finset.Ico t n).measurable_fun_sum (fun i _ ↦ hγ i)
include hγ in
theorem firstBelow_meas (n : ℕ) (x : ℝ) (hx : 0≤x) : Measurable (fun u ↦ firstBelow (γ u) n x hx) :=
  measurable_find (fun u ↦ below_exists (γ u) n x hx) (fun t ↦ measurableSet_le (tail_meas γ hγ n t) measurable_const)

noncomputable abbrev active (γ : U → ℕ → ℝ) (n : ℕ) (s : ℝ) := {u | s ≤ tail (γ u) n 0}
noncomputable def blockLength (γ : U → ℕ → ℝ) (n : ℕ) (s r : ℝ) (hr : 0<r) (u : U) := by
  classical
  exact if u ∈ active γ n s then ((block (γ u) n r hr).card : ℝ) else 0
include hγ in
theorem length_meas (n : ℕ) (s r : ℝ) (hr : 0<r) : Measurable (blockLength γ n s r hr) := by
  classical
  have ha := firstBelow_meas γ hγ n (6/r) (by positivity)
  have hb := firstBelow_meas γ hγ n (1/(16*r)) (by positivity)
  have hm : Measurable (fun u ↦ ((right (γ u) n r hr - left (γ u) n r hr : ℕ) : ℝ)) :=
    measurable_from_nat.comp ((measurable_of_countable (fun p : ℕ×ℕ ↦ p.1-p.2)).comp (hb.prodMk ha))
  unfold blockLength
  simp only [Nat.card_Ico,block]
  exact hm.ite (measurableSet_le (measurable_const (a:=s)) (tail_meas γ hγ n 0)) (measurable_const (a:=0))

omit [MeasurableSpace U] in
theorem length_range (n : ℕ) (s r : ℝ) (hr : 0<r) (u : U) : blockLength γ n s r hr u ∈ Icc 0 (n:ℝ) := by
  classical
  unfold blockLength
  split
  · constructor
    · positivity
    · rw [block,Nat.card_Ico]; exact_mod_cast (Nat.sub_le _ _).trans (below_le (γ u) n _ _)
  · exact ⟨le_rfl,by positivity⟩

include hγ in
theorem select_expected {J : ℕ} (hJ : 0<J) (n : ℕ) (s : ℝ) (r : Fin J → ℝ)
    (hr : ∀ j,0<r j) (hsep : ∀ i j, i<j → 96*r j≤r i) :
    ∃ j : Fin J, (∫ u, blockLength γ n s (r j) (hr j) u ∂ν) ≤ n/J := by
  classical
  let m (j : Fin J) := blockLength γ n s (r j) (hr j)
  have hi (j : Fin J) : Integrable (m j) ν := by
    apply (integrable_const (n:ℝ)).mono' (length_meas γ hγ n s _ _).aestronglyMeasurable
    exact ae_of_all _ (fun u ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (length_range γ n s _ _ u).1]
      using (length_range γ n s (r j) (hr j) u).2)
  have hsum (u : U) : (∑ j, m j u) ≤ n := by
    by_cases h : u ∈ active γ n s
    · simp only [m,blockLength,h,↓reduceIte,← Nat.cast_sum]
      exact_mod_cast length_budget (γ u) n r hr hsep
    · simp [m,blockLength,h]
  have ht := integral_mono (integrable_finsetSum _ (fun j _ ↦ hi j)) (integrable_const (n:ℝ)) hsum
  rw [integral_finsetSum _ (fun j _ ↦ hi j),integral_const,probReal_univ,one_smul] at ht
  by_contra! hh
  let _ : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  have hl := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun j _ ↦ hh j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have he : (J:ℝ)*(n/J) = n := by have hJ' : (0:ℝ)<J := Nat.cast_pos.mpr hJ; field_simp
  rw [he] at hl
  exact (not_lt_of_ge ht) hl
end Seed
end LastIterate.Schedules
