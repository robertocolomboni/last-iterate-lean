module

public import LastIterate.Tracking.MomentBound

/-! The conditional moment clause of `orbit:tracking` for the actual finite
maximum, including a bounded stopping-time start and history-known lag. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- The literal finite maximum of the Euclidean tracking distances. -/
@[expose] noncomputable def trackingError (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (s k : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (k+1)).sup' Finset.nonempty_range_add_one
    (fun j ↦ ‖(W (s+j) ω:E) - o.feasibleOrbit hη j (W s ω)‖)

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem trackingError_ge_iff (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (s k : ℕ) (ω : Ω) (r : ℝ) :
    r ≤ trackingError o hη W s k ω ↔
      ∃ j ≤ k, r ≤ ‖(W (s+j) ω:E) - o.feasibleOrbit hη j (W s ω)‖ := by
  simp [trackingError, Finset.le_sup'_iff]

omit [BorelSpace E] [IsProbabilityMeasure P] in
/-- A crude pathwise cap suffices for all moment integrability proofs.
It is not used as a substitute for the Gaussian tail. -/
theorem FiniteSampleRun.tracking_error_cap
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∀ s k : ℕ, s+k ≤ n → trackingError o hη W s k ω ≤ 2*k*η := by
  filter_upwards [run.steps] with ω hω
  intro s k hn
  let Q (i : ℕ) := o.feasibleOrbit hη i (W s ω)
  have hl (i) : ‖(Q (i+1):E) - Q i‖ ≤ η := by
    simpa [Q] using o.feasibleOrbit_step_le hη (by norm_num : (0:ℝ) ≤ 1)
      (fun _ hx _ hy ↦ p.abs_risk_sub_le hx hy) i (W s ω)
  have hb (i) (hi : i ≤ k) : ‖(W (s+i) ω:E)-Q i‖ ≤ 2*i*η := by
    induction i with
    | zero => simp [Q, ProxObjective.feasibleOrbit]
    | succ i ih =>
      have hWi := hω.motion hη.le (by norm_num) (show s+i < n by omega) (W (s+i) ω).2
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (W (s+i+1) ω:E) (W (s+i) ω:E) (Q (i+1):E)
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (W (s+i) ω:E) (Q i:E) (Q (i+1):E)
      rw [norm_sub_rev (Q i:E) (Q (i+1):E)] at h₂
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [hWi, h₁, h₂, hl i, ih (by omega)]
  apply Finset.sup'_le
  intro j hj
  have hj' : j ≤ k := by simpa using hj
  exact (hb j hj').trans (by gcongr)

theorem FiniteSampleRun.tracking_stopped_moment
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {v : ℝ} (hv : 2 ≤ v)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ ω, 0 < K ω) (hn : ∀ ω, σ ω+K ω ≤ n) :
    ∀ᵐ ω ∂P, (P[fun w ↦ (trackingError o hη W (σ w) (K w) w)^v | hσ.measurableSpace] ω)^(v⁻¹)
      ≤ 32*η*sqrt ((K ω:ℝ)*v) := by
  let A (ω : Ω) := trackingError o hη W (σ ω) (K ω) ω
  let S (ω : Ω) := η*sqrt (K ω)
  let U (ω : Ω) := A ω/S ω
  have hSp (ω) : 0 < S ω := mul_pos hη (sqrt_pos.mpr (Nat.cast_pos.mpr (hk ω)))
  have hApos (ω) : 0 ≤ A ω :=
    (trackingError_ge_iff o hη W _ _ _ _).mpr ⟨0, Nat.zero_le _, norm_nonneg _⟩
  have hUpos (ω) : 0 ≤ U ω := div_nonneg (hApos ω) (hSp ω).le
  have hSm : Measurable[hσ.measurableSpace] S :=
    measurable_const.mul ((measurable_of_countable (fun k : ℕ ↦ (k:ℝ))).comp hK).sqrt
  have hset (a : ℝ) : {ω | a ≤ U ω} = {ω | ω ∈ trackingEvent o hη W (σ ω) (K ω) a} := by
    ext ω
    change a ≤ A ω / S ω ↔ _
    rw [le_div_iff₀ (hSp ω)]
    simpa only [A, S, ← mul_assoc, trackingEvent, Set.mem_ofPred_eq] using
      trackingError_ge_iff o hη W (σ ω) (K ω) ω (a*η*sqrt (K ω))
  have hUm : Measurable U := by
    apply measurable_of_Ici
    intro a
    change MeasurableSet {ω | a ≤ U ω}
    rw [hset]
    let I := {i : ℕ × ℕ // i.1+i.2 ≤ n}
    let e (i : I) := {ω | σ ω = i.1.1} ∩ {ω | K ω = i.1.2} ∩ trackingEvent o hη W i.1.1 i.1.2 a
    have he : {ω | ω ∈ trackingEvent o hη W (σ ω) (K ω) a} = ⋃ i : I, e i := by
      ext ω
      constructor
      · intro h
        exact mem_iUnion.mpr ⟨⟨(σ ω,K ω), hn ω⟩, ⟨rfl,rfl⟩, h⟩
      · intro h
        obtain ⟨i, ⟨h₁,h₂⟩, h₃⟩ := mem_iUnion.mp h
        change ω ∈ trackingEvent o hη W (σ ω) (K ω) a
        rw [show σ ω = i.1.1 from h₁, show K ω = i.1.2 from h₂]
        exact h₃
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    have ht : MeasurableSet[hσ.measurableSpace] {ω | σ ω = i.1.1} := by
      simpa using hσ.measurableSet_eq_of_countable' i.1.1
    exact (hσ.measurableSpace_le _ (ht.inter (hK (measurableSet_singleton i.1.2)))).inter
      (run.trackingEvent_measurable o hη _ i.2)
  have hAcap : ∀ᵐ ω ∂P, A ω ≤ 2*n*η := (run.tracking_error_cap p o hη).mono fun ω hh ↦
    (hh _ _ (hn ω)).trans (by gcongr; have := hn ω; omega)
  have hUcap : ∀ᵐ ω ∂P, U ω ≤ 2*n := hAcap.mono fun ω hh ↦ by
    apply (div_le_iff₀ (hSp ω)).mpr
    have h := one_le_sqrt.mpr (show (1:ℝ) ≤ K ω by exact_mod_cast hk ω)
    exact hh.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hη.le h) (by positivity))
  have hUmoment := condExp_moment_of_tracking_tail hσ.measurableSpace_le hUm hUpos hUcap
    (fun a ha ↦ by rw [hset]; exact run.tracking_stopped_tail p o hη ha σ K hσ hK hk hn) hv
  have hformula : (fun ω ↦ (A ω)^v) = (fun ω ↦ (S ω)^v) * (fun ω ↦ (U ω)^v) := by
    funext ω
    rw [Pi.mul_apply, ← mul_rpow (hSp ω).le (hUpos ω)]
    congr 1
    exact (mul_div_cancel₀ (A ω) (hSp ω).ne').symm
  have hi {f : Ω → ℝ} (hf : Measurable f) (hp : ∀ ω, 0 ≤ f ω) {M : ℝ}
      (hM : ∀ᵐ ω ∂P, f ω ≤ M) : Integrable (fun ω ↦ (f ω)^v) P := by
    apply (integrable_const (M^v)).mono' (hf.pow_const v).aestronglyMeasurable
    filter_upwards [hM] with ω hh
    rw [Real.norm_of_nonneg (rpow_nonneg (hp ω) _)]
    exact rpow_le_rpow (hp ω) hh (by linarith)
  have hAeq : A = S*U := by
    funext ω
    change A ω = S ω*(A ω/S ω)
    exact (mul_div_cancel₀ (A ω) (hSp ω).ne').symm
  have hAm : Measurable A := hAeq ▸ (hSm.mono hσ.measurableSpace_le le_rfl).mul hUm
  have hfac := condExp_mul_of_stronglyMeasurable_left (μ := P)
    (hSm.pow_const v).stronglyMeasurable (hformula ▸ hi hAm hApos hAcap) (hi hUm hUpos hUcap)
  rw [← hformula] at hfac
  have hcn := condExp_nonneg (m := hσ.measurableSpace) (μ := P)
    (f := fun ω ↦ (A ω)^v) (Filter.Eventually.of_forall fun ω ↦ rpow_nonneg (hApos ω) v)
  filter_upwards [hfac, hUmoment, hcn] with ω hfacω hω hnn
  have hpow := hfacω.trans_le (mul_le_mul_of_nonneg_left hω (rpow_nonneg (hSp ω).le _))
  rw [← mul_rpow (hSp ω).le (by positivity)] at hpow
  apply (rpow_inv_le_iff_of_pos hnn (by positivity) (by linarith : 0 < v)).mpr
  convert hpow using 1
  congr 1
  dsimp [S]
  rw [sqrt_mul (Nat.cast_nonneg _)]
  ring

/-- Complete Lemma `orbit:tracking` from the manuscript's normalized
finite-sample problem. The population objective and its orbit are constructed
from the loss rather than passed as an oracle. Both numerical constants are
uniform in the horizon, the stopping dates, the law and the dimension. -/
theorem FiniteSampleRun.orbit_tracking
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hconv : Convex ℝ H) (hclosed : IsClosed H) (hη : 0 < η)
    (σ K : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun ω ↦ (σ ω : WithTop ℕ)))
    (hK : Measurable[hσ.measurableSpace] K) (hk : ∀ ω, 0 < K ω) (hn : ∀ ω, σ ω+K ω ≤ n) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let Emax := fun ω ↦ trackingError o hη W (σ ω) (K ω) ω
    (∀ a : ℝ, 4 ≤ a →
      P[({ω | a*η*sqrt (K ω) ≤ Emax ω}.indicator (fun _ ↦ (1:ℝ))) | hσ.measurableSpace]
        ≤ᵐ[P] fun _ ↦ exp (-(9/512)*a^2)) ∧
    (∀ v : ℝ, 2 ≤ v → ∀ᵐ ω ∂P,
      (P[fun w ↦ (Emax w)^v | hσ.measurableSpace] ω)^(v⁻¹) ≤ 32*η*sqrt ((K ω:ℝ)*v)) := by
  intro o Emax
  refine ⟨?_, fun _ hv ↦ run.tracking_stopped_moment p o hη hv σ K hσ hK hk hn⟩
  intro a ha
  have he : {ω | a*η*sqrt (K ω) ≤ Emax ω} =
      {ω | ω ∈ trackingEvent o hη W (σ ω) (K ω) a} := by
    ext ω
    exact trackingError_ge_iff o hη W _ _ _ _
  rw [he]
  exact run.tracking_stopped_tail p o hη ha σ K hσ hK hk hn

end LastIterate
