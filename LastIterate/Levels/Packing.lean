module

public import LastIterate.Levels.Scales
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The finite-dimensional volumetric estimate used for the directions of
lag-group witnesses. The packing bound is dimension-exponential, with no
extra dimension factor inside the base. -/

public section
namespace LastIterate
open Set Metric MeasureTheory Module
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem separated_direction_card (s : Finset E) {r : ℝ} (hr : 0<r)
    (hs : ∀ x∈s, ‖x‖≤1) (hsep : ∀ x∈s, ∀ y∈s, x≠y → r≤‖x-y‖) :
    (s.card:ℝ) ≤ (1+2/r)^(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ := r/2
  let R := δ+1
  have hδ : 0<δ := by dsimp [δ];positivity
  have hR : 0<R := by dsimp [R];positivity
  let A := ⋃ x∈s, ball x δ
  have hdis : Set.Pairwise (s : Set E) (fun x y ↦ Disjoint (ball x δ) (ball y δ)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    dsimp [δ]
    linarith only [hsep x hx y hy hxy]
  have hsub : A ⊆ ball (0:E) R := by
    refine iUnion₂_subset (fun x hx ↦ ball_subset_ball' ?_)
    rw [dist_zero_right]
    exact add_le_add_right (hs x hx) δ
  let d := finrank ℝ E
  have hvol : (s.card:ℝ≥0∞)*ENNReal.ofReal (δ^d)*μ (ball 0 1) ≤
      ENNReal.ofReal (R^d)*μ (ball 0 1) := calc
    _ = μ A := by
      dsimp only [A]
      rw [measure_biUnion_finset hdis (fun _ _ ↦ measurableSet_ball)]
      simp only [μ.addHaar_ball_of_pos _ hδ,Finset.sum_const,nsmul_eq_mul,mul_assoc,d]
    _ ≤ μ (ball (0:E) R) := measure_mono hsub
    _ = _ := μ.addHaar_ball_of_pos _ hR
  have hc := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).mp hvol
  have hreal := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) hc
  have hbase : (s.card:ℝ)*δ^d ≤ R^d := by simpa [ENNReal.toReal_ofReal (pow_nonneg hδ.le d)] using hreal
  have hh := (le_div_iff₀ (pow_pos hδ d)).mpr hbase
  rw [← div_pow] at hh
  have he : R/δ=1+2/r := by dsimp [R,δ];field_simp
  rwa [he] at hh

/-- A cover for every finite set of observed unit directions with radii r.
No measurability of the choice of the cover is required for pathwise counting. -/
theorem finite_direction_cover (s : Finset E) {r : ℝ} (hr : 0<r) (hs : ∀ x∈s, ‖x‖≤1) :
    ∃ t : Finset E, t⊆s ∧ ((t.card:ℝ) ≤ (1+2/r)^(finrank ℝ E)) ∧
      ∀ x∈s, ∃ y∈t, ‖x-y‖≤r := by
  classical
  let sep := fun t : Finset E ↦ ∀ x∈t,∀ y∈t,x≠y → r≤‖x-y‖
  let S := s.powerset.filter sep
  have hne : S.Nonempty := ⟨∅,by simp [S,sep]⟩
  obtain ⟨t,ht,hbest⟩ := S.exists_max_image Finset.card hne
  obtain ⟨hst,hsep⟩ := Finset.mem_filter.mp ht
  have hts := Finset.mem_powerset.mp hst
  refine ⟨t,hts,separated_direction_card t hr (fun x hx ↦ hs x (hts hx)) hsep,?_⟩
  intro x hx
  by_contra! hbad
  have hxt : x∉t := fun h ↦ by simpa using (hbad x h).trans_le (by simp [hr.le] : ‖x-x‖≤r)
  have hh : sep (insert x t) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact (hbad b hb').le
    · rcases Finset.mem_insert.mp hb with hbe | hb'
      · subst b
        rw [norm_sub_rev];exact (hbad a ha').le
      · exact hsep a ha' b hb' hab
  have hnew : insert x t∈S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hts),hh⟩
  have h := hbest _ hnew
  rw [Finset.card_insert_of_notMem hxt] at h
  omega

end LastIterate
