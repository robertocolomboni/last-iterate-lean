module
public import LastIterate.Refinement.PairVectors
/-! Charge each started grid point at the date it was first revealed.
Nothing in the (possibly future-dependent) acceptance decision is used.
The count of distinct started lags itself can be random. -/
public section
namespace LastIterate.Refinement
open Set Finset MeasureTheory Filter
open scoped BigOperators Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {G : Filtration ℕ mΩ}
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Localized tower law. A stopping time need not be bounded above by the
reveal date outside the event being charged. -/
theorem stopped_open_eq (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w : WithTop ℕ)))
    (s : ℕ) {E : Set Ω} (hE : MeasurableSet[G s] E) (hafter : ∀ w∈E,τ w≤s)
    {F : Ω → ℝ} (hi : Integrable F P) :
    P[E.indicator F | hτ.measurableSpace] =ᵐ[P]
      P[E.indicator (P[F | G s]) | hτ.measurableSpace] := by
  have he := G.le s _ hE
  have hfi := hi.indicator he
  have hgi : Integrable (E.indicator (P[F | G s])) P := integrable_condExp.indicator he
  apply ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hgi
    (fun _ _ _ ↦ integrable_condExp.integrableOn) _ stronglyMeasurable_condExp.aestronglyMeasurable
  intro A hA _
  rw [setIntegral_condExp hτ.measurableSpace_le hfi hA,setIntegral_indicator he,setIntegral_indicator he]
  have e : A∩E=(A∩{w | (τ w : WithTop ℕ)≤(s:WithTop ℕ)})∩E := by
    ext w; constructor
    · rintro ⟨ha,hh⟩; exact ⟨⟨ha,WithTop.coe_le_coe.mpr (hafter _ hh)⟩,hh⟩
    · rintro ⟨⟨ha,_⟩,hh⟩; exact ⟨ha,hh⟩
  exact (setIntegral_condExp (G.le s) hi (e ▸ (hA.2 s).inter hE)).symm

namespace GridRecords
@[expose] def firstAt (J : GridRecords G n) (s N : ℕ) : Set Ω :=
  {w | N∈J.grid s w ∧ ∀ t<s,N∉J.grid t w}
theorem firstAt_measurable (J : GridRecords G n) (s N : ℕ) : MeasurableSet[G s] (J.firstAt s N) := by
  have e : J.firstAt s N={w | N∈J.grid s w}∩⋂ t ∈ Finset.range s,({w | N∈J.grid t w})ᶜ := by
    ext w; simp [firstAt]
  rw [e]
  exact (J.revealed s N).inter (.iInter fun t ↦ .iInter fun ht ↦ (G.mono (mem_range.mp ht).le _ (J.revealed t N)).compl)

theorem start_indicator_eq (J : GridRecords G n) (F : ℕ → Ω → ℝ) (N : ℕ) (w : Ω) :
    (J.started N).indicator (F N) w=∑ s∈range (n+1),(J.firstAt s N).indicator (F N) w := by
  by_cases h : w∈J.started N
  · have hd : ∃ s,N∈J.grid s w := h
    let s := Nat.find hd
    have hs : N∈J.grid s w := Nat.find_spec hd
    have hf : w∈J.firstAt s N := ⟨hs,fun _ ht ↦ Nat.find_min hd ht⟩
    rw [indicator_of_mem h,sum_eq_single s,indicator_of_mem hf]
    · intro t _ hts
      apply indicator_of_notMem
      rintro ⟨ht,hfirst⟩
      exact hts (le_antisymm (le_of_not_gt (fun hst ↦ hfirst s hst hs)) (Nat.find_min' hd ht))
    · intro hns; exfalso; apply hns; exact mem_range.mpr (by have := J.within_horizon s w N hs; omega)
  · rw [indicator_of_notMem h]; symm; apply sum_eq_zero; intro s _
    exact indicator_of_notMem (fun (hh : w∈J.firstAt s N) ↦ h ⟨s,hh.1⟩) _

theorem live_sum_eq (J : GridRecords G n) (F : ℕ → Ω → ℝ) (w : Ω) :
    (∑ N∈J.live w,F N w)=∑ p∈(Finset.Icc 1 n) ×ˢ range (n+1),(J.firstAt p.2 p.1).indicator (F p.1) w := by
  rw [sum_product,live,sum_filter]
  apply sum_congr rfl; intro N _
  simpa [indicator_apply] using J.start_indicator_eq F N w

/-- For each lag the reveal-time conditional charge is bounded only on
the event where it is opened. The resulting *conditional* charge at an
earlier stopping history is bounded by the deterministic capacity times
that bound, without conditioning on the random number of lags. -/
theorem stopped_opening_charge (J : GridRecords G n) (F : ℕ → Ω → ℝ) (C : ℝ) (hC : 0≤C)
    (cap : ℕ) (hcap : ∀ w,(J.live w).card≤cap)
    (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w : WithTop ℕ)))
    (hstart : ∀ s w N,N∈J.grid s w → τ w≤s)
    (hi : ∀ N∈Finset.Icc 1 n,Integrable (F N) P)
    (hlocal : ∀ N∈Finset.Icc 1 n,∀ s,∀ᵐ w ∂P,N∈J.grid s w → P[F N | G s] w≤C) :
    P[fun w ↦ ∑ N∈J.live w,F N w | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ C*(cap:ℝ) := by
  let S := (Finset.Icc 1 n) ×ˢ range (n+1)
  let U (p : ℕ × ℕ) := (J.firstAt p.2 p.1).indicator (F p.1)
  let V (p : ℕ × ℕ) := (J.firstAt p.2 p.1).indicator (P[F p.1 | G p.2])
  have hm (p : ℕ×ℕ) := G.le p.2 _ (J.firstAt_measurable p.2 p.1)
  have hU p (hp : p∈S) : Integrable (U p) P := (hi _ (mem_product.mp hp).1).indicator (hm p)
  have hV p : Integrable (V p) P := integrable_condExp.indicator (hm p)
  have eq (p) (hp : p∈S) : P[U p | hτ.measurableSpace] =ᵐ[P] P[V p | hτ.measurableSpace] :=
    stopped_open_eq τ hτ p.2 (J.firstAt_measurable ..) (fun w hw ↦ hstart _ w _ hw.1) (hi _ (mem_product.mp hp).1)
  have eqsum : P[∑ p∈S,U p | hτ.measurableSpace] =ᵐ[P] P[∑ p∈S,V p | hτ.measurableSpace] := by
    refine (condExp_finsetSum hU _).trans ((?_: _ =ᵐ[P] _).trans (condExp_finsetSum (fun p _ ↦ hV p) _).symm)
    filter_upwards [ae_all_iff.mpr (fun p ↦ ae_all_iff.mpr (eq p))] with w hw
    simp only [Finset.sum_apply]
    exact sum_congr rfl (fun p hp ↦ hw p hp)
  have hle : (∑ p∈S,V p) ≤ᵐ[P] fun _ ↦ C*(cap:ℝ) := by
    have hall : ∀ᵐ w ∂P,∀ N,∀ hN : N∈Finset.Icc 1 n,∀ s,N∈J.grid s w → P[F N | G s] w≤C :=
      ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun hN ↦ ae_all_iff.mpr (hlocal N hN)
    filter_upwards [hall] with w hw
    simp only [Finset.sum_apply]
    calc
      _ ≤ ∑ p∈S,(J.firstAt p.2 p.1).indicator (fun _ ↦ C) w := by
        apply sum_le_sum; intro p hp; by_cases hh : w∈J.firstAt p.2 p.1
        · simp only [V,indicator_of_mem hh]; exact hw _ (mem_product.mp hp).1 _ hh.1
        · simp [V,hh]
      _ = ∑ N∈J.live w,C := (J.live_sum_eq (fun _ _ ↦ C) w).symm
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcap w) : ((J.live w).card:ℝ)≤cap) hC
  have he : (fun w ↦ ∑ N∈J.live w,F N w)=∑ p∈S,U p := by ext w; simpa [U,S] using J.live_sum_eq F w
  rw [he]
  refine eqsum.le.trans ((condExp_mono (integrable_finsetSum' _ (fun p _ ↦ hV p)) (integrable_const _) hle).trans ?_)
  rw [condExp_of_stronglyMeasurable hτ.measurableSpace_le stronglyMeasurable_const (integrable_const _)]

end GridRecords
end LastIterate.Refinement
