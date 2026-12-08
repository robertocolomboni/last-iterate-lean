module

public import LastIterate.Panel.LocalSelection
public import LastIterate.Panel.LocalThinning
public import LastIterate.Forecast.Measurability

/-! # The true sampled low-risk count, from the half-window means and floor -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators

theorem reverse_suffix_sum {E : Type*} [AddCommMonoid E] (f : ℕ → E) {j n : ℕ} (hj : j≤n) :
    ∑ l∈Finset.Icc 1 j,f (n-l) = ∑ l∈Finset.range j,f (n-j+l) := by
  have he : Finset.Icc 1 j = Finset.Ico 1 (j+1) := by ext l; simp
  rw [he,Finset.sum_Ico_eq_sum_range,show j+1-1=j by omega,← Finset.sum_range_reflect (fun l ↦ f (n-j+l)) j]
  apply Finset.sum_congr rfl
  intro l hl
  have := Finset.mem_range.mp hl
  congr 1; omega

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ}

/-- The same measurable exceptional set works with any pathwise proof of
the bad fraction, in particular one valid only on the variation event.
Its probability is charged without conditioning on this event. -/
theorem sampled_low_risk (h₀ : m₀≤m) (hm : m≤mΩ) {K : Ω → Fin r → ℕ} (hK : Measurable K)
    (hind : Indep m (MeasurableSpace.comap K inferInstance) P) {Q t : ℕ} (hQ : 0<Q) (ht : 0<t)
    (hl : P.map K = Cross.rowLaw Q r t) (R : ℕ → Ω → ℝ) (hR : ∀ j,Measurable[m] (R j))
    (b : Ω → ℝ) (hb : Measurable[m] b) {δ γ : ℝ} (hδ : 0<δ) (hγ : 0<γ) :
    let T (i:Fin r) := t*Q^i.val
    ∃ B : Set Ω, MeasurableSet[m ⊔ MeasurableSpace.comap K inferInstance] B ∧
      CondSmall P m₀ B (exp (-(3/4:ℝ)*γ*r)) ∧ ∀ᵐ ω ∂P, ω∉B →
        (∀ i,∀ j∈Finset.Icc 1 (2*T i), b ω-δ ≤ R j ω) →
        (∀ i,∑ j∈Finset.Icc 1 (2*T i), R j ω ≤ (2*T i:ℕ)*(b ω+δ)) →
        ((Finset.univ.filter fun i:Fin r ↦ b ω+32*δ/γ < R (K ω i) ω).card:ℝ) < γ*r := by
  classical
  intro T
  let ν (i:Fin r) := Cross.lagLaw (T i)
  let (i:Fin r) : IsProbabilityMeasure (ν i) := Cross.lagLaw_probability (Nat.mul_pos ht (pow_pos hQ _))
  let D (i:Fin r) := Finset.Ico (T i) (2*T i)
  let A (i:Fin r) (ω:Ω) : Set ℕ := ↑((D i).filter fun j ↦ b ω + 32*δ/γ < R j ω)
  have hA (i) : MeasurableSet[m.prod inferInstance] {p : Ω × ℕ | p.2 ∈ A i p.1} := by
    let : MeasurableSpace Ω := m
    change MeasurableSet {p : Ω × ℕ | p.2∈(D i).filter fun j ↦ b p.1 + 32*δ/γ < R j p.1}
    simp only [Finset.mem_filter]
    exact (measurable_snd (D i).measurableSet).inter (measurableSet_lt
      ((hb.comp measurable_fst).add_const _) (measurable_from_prod_countable_left (fun j ↦ hR j)))
  let G := {ω | ∀ i,(ν i).real (A i ω) ≤ γ/8}
  have hG : MeasurableSet[m] G := by
    let : MeasurableSpace Ω := m
    simp only [G,ofPred_forall]
    exact MeasurableSet.iInter (fun i ↦ measurableSet_le (measurable_measure_prodMk_left (ν:=ν i) (hA i)).ennreal_toReal measurable_const)
  obtain ⟨hbm,hbc⟩ := condExp_independent_thinning hm ν hK hind hl A hA hG (fun _ hω i ↦ hω i)
  let B := {ω | ω∈G ∧ γ*r ≤ violationSum (fun i ↦ A i ω) (K ω)}
  refine ⟨B,hbm,CondSmall.tower h₀ hm hbc,?_⟩
  filter_upwards [uniform_lags_ae hQ ht hK hl] with ω hvalid
  intro hω hfl hav
  have hg : ω∈G := fun i ↦ uniform_half_suffix_bad (Nat.mul_pos ht (pow_pos hQ _)) (fun j ↦ R j ω)
    hδ hγ (hfl i) (hav i)
  have hsmall : violationSum (fun i ↦ A i ω) (K ω) < γ*r := lt_of_not_ge (fun he ↦ hω ⟨hg,he⟩)
  have he (i : Fin r) : (A i ω).indicator (fun _ ↦ (1:ℝ)) (K ω i) =
      if b ω+32*δ/γ < R (K ω i) ω then 1 else 0 := by
    have hmem : K ω i∈D i := hvalid i
    by_cases h : b ω+32*δ/γ < R (K ω i) ω <;> simp [A,h,hmem]
  simpa only [violationSum,he,Finset.sum_boole] using hsmall

end LastIterate.Panel
