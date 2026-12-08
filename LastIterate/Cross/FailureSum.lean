module

public import LastIterate.Cross.BadStarts

/-! A rejected or absent comparison is not charged. The Markov/local
panel estimate is required only on the predictable start mask. Disjoint
first-crossing cells remove the time horizon from the final union bound. -/

public section
namespace LastIterate.Cross
open Set Filter MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem probReal_masked_condExp {A I : Set Ω} (hm : m≤mΩ) (hI : MeasurableSet[m] I)
    (hA : MeasurableSet A) {ε : ℝ}
    (hb : ∀ᵐ w ∂P, w∈I → P[A.indicator (fun _ ↦ (1:ℝ)) | m] w≤ε) :
    P.real (I∩A)≤ε*P.real I := by
  have hloc : P[A.indicator (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P.restrict I] (fun _ ↦ ε) :=
    (ae_restrict_iff' (hm _ hI)).mpr hb
  have h := integral_mono_ae (integrable_condExp.integrableOn (s := I)) ((integrable_const ε (μ := P)).integrableOn) hloc
  rw [setIntegral_condExp hm ((integrable_const _).indicator hA) hI,integral_indicator hA] at h
  simpa [Measure.restrict_restrict hA,mul_comm,inter_comm] using h

theorem sum_crossing_failures {c : ℕ} (ℱ : Filtration ℕ mΩ) (τ : Ω → ℕ)
    (active fail : Fin (c+1) → Set Ω) (hact : ∀ i,MeasurableSet[ℱ i.val] (active i))
    (hdate : ∀ i w,w∈active i → τ w=i.val) (hm : ∀ i,MeasurableSet (fail i))
    {ε : ℝ} (hε : 0≤ε)
    (ht : ∀ i, ∀ᵐ w ∂P,w∈active i → P[(fail i).indicator (fun _ ↦ (1:ℝ)) | ℱ i.val] w≤ε) :
    P.real (⋃ i,active i∩fail i)≤ε := by
  have hd : Pairwise (Function.onFun Disjoint active) := by
    intro i j hn
    apply disjoint_left.mpr
    intro w hi hj
    exact hn (Fin.ext ((hdate _ _ hi).symm.trans (hdate _ _ hj)))
  have hp : ∑ i, P.real (active i)≤1 := by
    rw [← measureReal_iUnion_fintype hd (fun i ↦ ℱ.le _ _ (hact i))]
    exact measureReal_le_one
  refine (measureReal_iUnion_fintype_le (μ := P) _).trans ((Finset.sum_le_sum (fun i _ ↦
    probReal_masked_condExp (ℱ.le i.val) (hact i) (hm i) (ht i))).trans ?_)
  rw [← Finset.mul_sum]
  simpa using mul_le_mul_of_nonneg_left hp hε

theorem sum_level_failures {m c : ℕ} (ℱ : Filtration ℕ mΩ) (V : ℕ → Ω → ℝ) (level : Fin m → ℝ)
    (active fail : Fin m → Fin (c+1) → Set Ω) (hact : ∀ i j,MeasurableSet[ℱ j.val] (active i j))
    (hdate : ∀ i j w,w∈active i j → firstCross V c (level i) w=j.val)
    (hm : ∀ i j,MeasurableSet (fail i j)) {ε : ℝ} (hε : 0≤ε)
    (ht : ∀ i j, ∀ᵐ w ∂P,w∈active i j → P[(fail i j).indicator (fun _ ↦ (1:ℝ)) | ℱ j.val] w≤ε) :
    P.real (⋃ i, ⋃ j,active i j∩fail i j)≤m*ε := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ sum_crossing_failures ℱ
    (firstCross V c (level i)) (active i) (fail i) (hact i) (hdate i) (hm i) hε (ht i))
  exact (measureReal_iUnion_fintype_le (μ := P) _).trans (by simpa using h)

end LastIterate.Cross
