module

public import LastIterate.Forecast.Midpoint

/-! Convenient numerical two-term forms of conditional finite Jensen. -/

public section
namespace LastIterate
open Filter MeasureTheory Real

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem condExp_two_majorants {v a b : ℝ} (hv : 1≤v) (ha : 0≤a) (hb : 0≤b) (ht : 0<a+b)
    (X Y Z B : Ω → ℝ) (hX : Measurable X) (hX₀ : ∀ w,0≤X w)
    (hY₀ : ∀ w,0≤Y w) (hZ₀ : ∀ w,0≤Z w) (hB₀ : ∀ w,0≤B w)
    (hdom : ∀ w, X w≤a*Y w+b*Z w)
    (hYi : Integrable (fun w ↦ (Y w)^v) P) (hZi : Integrable (fun w ↦ (Z w)^v) P)
    (hY : P[fun w ↦ (Y w)^v | m] ≤ᵐ[P] fun w ↦ (B w)^v)
    (hZ : P[fun w ↦ (Z w)^v | m] ≤ᵐ[P] fun w ↦ (B w)^v) :
    P[fun w ↦ (X w)^v | m] ≤ᵐ[P] fun w ↦ ((a+b)*B w)^v := by
  let c := fun i : Bool ↦ if i then a else b
  let U := fun i : Bool ↦ if i then Y else Z
  apply condExp_weighted_random_majorant hv ht Finset.univ c _ _ U _ _ B hB₀ _ hX hX₀
  · exact Filter.Eventually.of_forall fun w ↦ by simpa [c,U,add_comm] using hdom w
  · intro i _
    cases i <;> simp [c,ha,hb]
  · simp [c]
  · intro i _
    cases i
    · exact hZ₀
    · exact hY₀
  · intro i _
    cases i
    · exact hZi
    · exact hYi
  · intro i _
    cases i
    · exact hZ
    · exact hY

end LastIterate
