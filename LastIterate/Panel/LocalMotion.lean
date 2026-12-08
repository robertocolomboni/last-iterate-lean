module

public import LastIterate.Tracking.DissSize
public import LastIterate.Panel.FiniteAnchors

/-! # Conditional motion tails and the common tangent floor in `panel:local` -/
public section
namespace LastIterate.Panel

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped RealInnerProductSpace BigOperators

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Markov at `e` times a conditional `Lᵘ` bound. No conditional
probability kernel or regularity assumption on the history is used. -/
theorem condExp_moment_tail {V : Ω → ℝ} (hV : Measurable V) (hn : ∀ x,0 ≤ V x) {b u : ℝ}
    (hb : 0 < b) (hu : 0 < u) (hi : Integrable (fun x ↦ (V x)^u) P)
    (h : P[fun x ↦ (V x)^u | m] ≤ᵐ[P] fun _ ↦ b^u) :
    P[({x | exp 1*b ≤ V x}).indicator (fun _ ↦ (1:ℝ)) | m] ≤ᵐ[P] fun _ ↦ exp (-u) := by
  let B := {x | exp 1*b ≤ V x}
  let C := (exp 1*b)^u
  have hC : 0 < C := rpow_pos_of_pos (by positivity) _
  have hI : Integrable (B.indicator (fun _ ↦ (1:ℝ))) P := (integrable_const _).indicator (measurableSet_le measurable_const hV)
  have hmaj : C • B.indicator (fun _ ↦ (1:ℝ)) ≤ᵐ[P] fun x ↦ (V x)^u := .of_forall fun x ↦ by
    by_cases hx : x ∈ B
    · simpa [hx] using rpow_le_rpow (by positivity) hx hu.le
    · simpa [hx] using rpow_nonneg (hn x) u
  have hm := condExp_mono (m := m) (hI.smul C) hi hmaj
  have he := condExp_smul (μ := P) C (B.indicator (fun _ ↦ (1:ℝ))) m
  filter_upwards [h,hm,he] with x hx h₁ h₂
  apply (mul_le_mul_iff_right₀ hC).mp
  change C * _ ≤ C*exp (-u)
  rw [h₂] at h₁
  refine (h₁.trans hx).trans_eq ?_
  change b^u = (exp 1*b)^u*exp (-u)
  rw [mul_rpow (exp_pos _).le hb.le,← exp_mul,one_mul, mul_right_comm,← exp_add,add_neg_cancel,exp_zero,one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ}

/-- The exact motion quantity in `panel:motion`: unlike the dissipation
maximum this uses only the residual at the start and adds it to motion. -/
@[expose] noncomputable def panelMotion (o : ProxObjective H F) (η : ℝ) (W : ℕ → Ω → H) (s j : ℕ) (ω : Ω) :=
  windowMotion W s j ω + o.proxDisplacement (j*η) (W s ω)

omit mΩ in
theorem panelMotion_bounds (o : ProxObjective H F) {η : ℝ} (hη : 0 < η) (W : ℕ → Ω → H)
    (s : ℕ) {j : ℕ} (hj : 0 < j) (ω : Ω) {M : ℝ} (hm : panelMotion o η W s j ω ≤ M) :
    o.proxDisplacement (j*η) (W s ω) ≤ M ∧ ∀ i ≤ j, ‖(W (s+i) ω:E)-W s ω‖ ≤ M := by
  have hR : 0 ≤ o.proxDisplacement (j*η) (W s ω) := by rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hj) hη)]; positivity
  have hW (i) (hi : i ≤ j) : ‖(W (s+i) ω:E)-W s ω‖ ≤ windowMotion W s j ω :=
    Finset.le_sup' (s := Finset.range (j+1)) (b := i) (fun l ↦ ‖(W (s+l) ω:E)-W s ω‖) (by simpa using hi)
  have hW₀ := (norm_nonneg _).trans (hW 0 (by omega))
  change windowMotion W s j ω + o.proxDisplacement (j*η) (W s ω) ≤ M at hm
  exact ⟨by linarith only [hW₀,hm],fun i hi ↦ (hW i hi).trans (by linarith only [hR,hm])⟩

omit mΩ in
/-- Combining the actual proximal orbit estimates with the tangent-lemma
plane gives one lower floor simultaneously over every full-window iterate. -/
theorem panel_tangent_floor (o : ProxObjective H F) {η : ℝ} (hη : 0 < η) (W : ℕ → Ω → H)
    (s : ℕ) {j : ℕ} (hj : 0 < j) (ω : Ω) {u K : ℝ} (hu : 1 ≤ u) (hK : 0 ≤ K)
    (hm : panelMotion o η W s j ω ≤ K*η*sqrt (j*u)) (M : E → ℝ)
    (hM : ∀ y ∈ H, let q := o.feasibleOrbit hη j (W s ω);
      F q - supportSlope H F q * ‖y-q‖ - 3*η ≤ M y) :
    ∀ i ≤ j, F (o.feasibleOrbit hη j (W s ω)) - (12*K^2+3)*η*u ≤ M (W (s+i) ω) := by
  intro i hi
  let M₀ := K*η*sqrt (j*u)
  let q := o.feasibleOrbit hη j (W s ω)
  let R := o.proxDisplacement (j*η) (W s ω)
  obtain ⟨hr,hw⟩ := panelMotion_bounds o hη W s hj ω hm
  have horb := o.orbit_est hη (W s ω).property hj
  have hdist := horb.1 j le_rfl
  have hs := horb.2.2
  change ‖(q:E)-W s ω‖ ≤ 3*‖_ - _‖ at hdist
  change supportSlope H F q ≤ 3*‖_ - _‖/((j:ℝ)*η) at hs
  rw [← o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hj) hη)] at hdist hs
  have hD : ‖(W (s+i) ω:E)-q‖ ≤ 4*M₀ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (W (s+i) ω:E) (W s ω:E) (q:E)
    rw [norm_sub_rev (W s ω:E) (q:E)] at hh
    linarith only [hh,hdist,hr,hw i hi]
  have hden : 0 < (j:ℝ)*η := mul_pos (Nat.cast_pos.mpr hj) hη
  have hS : supportSlope H F q ≤ 3*M₀/((j:ℝ)*η) := hs.trans (by gcongr)
  have hprod := mul_le_mul hS hD (norm_nonneg _) (by dsimp [M₀]; positivity)
  have hsq : M₀^2 = K^2*η^2*(j*u) := by dsimp [M₀]; rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  have hval : (3*M₀/((j:ℝ)*η))*(4*M₀) = 12*K^2*η*u := by
    field_simp [hden.ne']; nlinarith only [hsq]
  rw [hval] at hprod
  have hf := hM _ (W (s+i) ω).property
  change F q - supportSlope H F q * ‖(W (s+i) ω:E)-q‖ - 3*η ≤ M _ at hf
  change F q - _ ≤ _
  nlinarith only [hprod,hf,mul_le_mul_of_nonneg_left hu hη.le]

end LastIterate.Panel
