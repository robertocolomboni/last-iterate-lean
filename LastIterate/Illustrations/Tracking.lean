module
public import LastIterate.Tracking.Foundation

/-! The drawing before orbit:tracking is in physical units, before G is normalized. -/
public section
namespace LastIterate.Illustrations
open Set MeasureTheory
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Set E} {F f : E → ℝ} {w w' q q' : E} {η G : ℝ}

theorem tracking_general_step (hη : 0<η) (hw : w∈H) (hc : ConvexOn ℝ H F)
    (hq : IsExactProx H F η q q')
    (hst : 2*η*(f w-f q')≤‖w-q'‖^2-‖w'-q'‖^2+η^2*G^2) :
    ‖w'-q'‖^2+‖q'-q‖^2≤‖w-q‖^2+η^2*G^2+2*η*((F w-F q')-(f w-f q')) := by
  have hh := proximal_three_point hη hq.1 hw hc hq.2
  rw [norm_sub_rev q w,norm_sub_rev q' w] at hh
  linarith only [hh,hst]

variable [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : E → Z → ℝ} [MeasurableSpace E] [ProperSpace E]
theorem tracking_bracket_bound (p : PopulationLossOn H μ loss G)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hG : 0≤G)
    (w q : H) (z : Z) :
    let q' := o.prox η hη q
    |(populationRisk μ loss w-populationRisk μ loss q')-(loss w z-loss q' z)|≤
      2*G*(‖(w:E)-q‖+η*G) := by
  intro q'
  have hq' : q'∈H := (o.prox_spec hη q).1
  have hs := o.feasibleOrbit_step_le hη hG (fun _ hx _ hy ↦ p.abs_risk_sub_le hx hy) 0 q
  have hsq : ‖(q:E)-q'‖≤η*G := by
    simpa [q',ProxObjective.feasibleOrbit,ProxObjective.orbit_succ,norm_sub_rev (q:E)] using hs
  have ht := dist_triangle (w:E) (q:E) q'
  simp only [dist_eq_norm] at ht
  have hd := ht.trans (add_le_add_right hsq _)
  have hh := (abs_sub _ _).trans (add_le_add (p.abs_risk_sub_le w.2 hq') (p.sample_lipschitz _ w.2 _ hq' z))
  linarith only [hh,mul_le_mul_of_nonneg_left hd hG]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
  {seed : InitialInformation Ω} {W : ℕ → Ω → H} {S : ℕ → Ω → Z} {n : ℕ} {x₀ : H}
/-- Both prediction points are known in the actual old history. The needed
integrability follows from finite motion, not a diameter or bounded-loss assumption. -/
theorem tracking_noise_centered
    (run : FiniteSampleRun P μ H loss η G n x₀ seed W S) (p : PopulationLossOn H μ loss G)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hG : 0≤G) {s i : ℕ} (hi : s+i<n) :
    let Q := fun ω ↦ o.feasibleOrbit hη (i+1) (W s ω)
    let B := fun ω ↦ (populationRisk μ loss (W (s+i) ω)-populationRisk μ loss (Q ω))-
      (loss (W (s+i) ω) (S (s+i) ω)-loss (Q ω) (S (s+i) ω))
    Integrable B P ∧ P[B | run.filtration (s+i)] =ᵐ[P] 0 := by
  intro q B
  let Q (j : ℕ) (ω : Ω) := o.feasibleOrbit hη j (W s ω)
  have hQ (j : ℕ) (ω : Ω) : ‖(Q j ω:E)-Q (j+1) ω‖≤η*G := by
    rw [norm_sub_rev]
    exact o.feasibleOrbit_step_le hη hG (fun _ hx _ hy ↦ p.abs_risk_sub_le hx hy) j _
  have hd (j : ℕ) (ω : Ω) : ‖(W (s+j) ω:E)-Q (j+1) ω‖≤‖(W (s+j) ω:E)-Q j ω‖+η*G :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Q j ω:E) _).trans (add_le_add_right (hQ j ω) _)
  let ji : Fin n := ⟨s+i,hi⟩
  apply p.predictable_comparison_centered hG (run.filtration.le _) _ _ (run.adapted _ hi.le)
    (((o.feasibleOrbit_measurable hη (i+1)).comp (run.adapted s (by omega))).mono
      (run.filtration.mono (Nat.le_add_right s i)) le_rfl) (run.observed ji) (run.fresh_indep ji) (run.law ji)
    (M:=2*i*(η*G)+η*G)
  filter_upwards [run.steps] with ω hω
  apply (hd i ω).trans
  apply add_le_add_left
  induction i with
  | zero => simp [Q,ProxObjective.feasibleOrbit]
  | succ i ih =>
    have hm := hω.motion hη.le hG (show s+i<n by omega) (W (s+i) ω).2
    have ht := norm_sub_le_norm_sub_add_norm_sub (W (s+i+1) ω:E) (W (s+i) ω:E) (Q (i+1) ω:E)
    change ‖(W (s+i+1) ω:E)-Q (i+1) ω‖≤2*(i+1:ℕ)*(η*G)
    rw [Nat.cast_succ]
    linarith only [hm,ht,hd i ω,ih (by omega)]

end LastIterate.Illustrations
