module

public import LastIterate.Tracking.Displacement
public import LastIterate.Tracking.Lookback

/-! Pathwise decomposition of the residual at the start of the final m dates.
The schedule is deterministic once the starting date and lag are specified. -/

public section
namespace LastIterate
open Set Real

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {μ : MeasureTheory.Measure Z} {H : Set E} {loss : E → Z → ℝ} {η : ℝ}

@[expose] noncomputable def scaledResidual (o : ProxObjective H (populationRisk μ loss))
    (η : ℝ) (k : ℕ) (x : E) : ℝ := o.proxDisplacement (k*η) x / (η*sqrt k)

@[expose] noncomputable def scaledTracking (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (s k : ℕ) (ω : Ω) : ℝ :=
  trackingError o hη W s k ω / (η*sqrt k)

/-- Perturb the endpoint of the long orbit, and put both residuals and the
tracking error in their own natural units. The exact retained fraction is 1/2. -/
theorem normalized_lookback36 (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (u : ℕ) {k : ℕ} (hk : 0 < k) (ω : Ω) :
    scaledResidual o η k (W (u+36*k) ω) ≤ 6*scaledTracking o hη W u (36*k) ω +
      (1/2)*scaledResidual o η (36*k) (W u ω) := by
  have hh := o.residual_lookback36 hη (W u ω).2 (W (u+36*k) ω) hk
  have hE := (trackingError_ge_iff o hη W u (36*k) ω
      ‖(W (u+36*k) ω:E)-o.orbit η hη (W u ω) (36*k)‖).mpr ⟨36*k,le_rfl,le_rfl⟩
  have hex : sqrt ((36*k:ℕ):ℝ) = 6*sqrt k := by
    push_cast
    rw [sqrt_mul (by norm_num)]
    rw [show (36:ℝ) = (6:ℝ)^2 by norm_num, sqrt_sq (by norm_num)]
  unfold scaledResidual scaledTracking
  rw [hex]
  have hs : 0 < sqrt (k:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  apply (div_le_iff₀ (mul_pos hη hs)).mpr
  have h1 := hh.trans (add_le_add_left hE _)
  convert h1 using 1
  field_simp
  ring

/-- Deterministic last-window comparison, simultaneously at all intermediate
dates; the two source terms are the residual at the window start and tracking. -/
theorem window_motion_le_three_residual_add_tracking
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) (W : ℕ → Ω → H)
    (s : ℕ) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j ≤ N) (ω : Ω) :
    ‖(W (s+j) ω:E) - W s ω‖ ≤ 3*o.proxDisplacement (N*η) (W s ω) + trackingError o hη W s N ω := by
  let x := (W s ω:E)
  let q := o.orbit η hη x j
  have he := (trackingError_ge_iff o hη W s N ω ‖(W (s+j) ω:E)-q‖).mpr ⟨j,hj,le_rfl⟩
  have hd := (o.orbit_est hη (W s ω).2 hN).1 j hj
  have ht := norm_sub_le_norm_sub_add_norm_sub (W (s+j) ω:E) q x
  rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hN) hη)]
  change ‖q-x‖ ≤ _ at hd
  change ‖(W (s+j) ω:E) - x‖ ≤ _
  linarith only [he,hd,ht]

theorem shorter_residual_in_window
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) (W : ℕ → Ω → H)
    (s : ℕ) {N k j : ℕ} (hk : 0 < k) (hkN : k ≤ N) (hj : j ≤ N) (ω : Ω) :
    o.proxDisplacement (k*η) (W (s+j) ω) ≤
      4*o.proxDisplacement (N*η) (W s ω) + trackingError o hη W s N ω := by
  have hN := hk.trans_le hkN
  have h₁ := o.proxDisplacement_le_add_dist (mul_pos (Nat.cast_pos.mpr hk) hη) (W (s+j) ω) (W s ω)
  have h₂ := o.proxDisplacement_mono (mul_pos (Nat.cast_pos.mpr hk) hη)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN : (k:ℝ) ≤ N) hη.le) (W s ω)
  have h₃ := window_motion_le_three_residual_add_tracking o hη W s hN hj ω
  linarith only [h₁,h₂,h₃]

theorem terminal_lookback_residual (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (s : ℕ) {N k j : ℕ} (hk : 0 < k)
    (hkN : k ≤ N) (hNk : N ≤ 38*k) (hj : j ≤ N) (ω : Ω) :
    scaledResidual o η k (W (s+j) ω) ≤
      7*(4*scaledResidual o η N (W s ω) + scaledTracking o hη W s N ω) := by
  have hN := hk.trans_le hkN
  have hk' := sqrt_pos.mpr (Nat.cast_pos.mpr hk : (0:ℝ)<k)
  have hN' := sqrt_pos.mpr (Nat.cast_pos.mpr hN : (0:ℝ)<N)
  have hroot : sqrt (N:ℝ) ≤ 7*sqrt k := by
    have hh : (N:ℝ) ≤ 38*(k:ℝ) := by exact_mod_cast hNk
    nlinarith [sq_sqrt (Nat.cast_nonneg N), sq_sqrt (Nat.cast_nonneg k)]
  have hbase := shorter_residual_in_window o hη W s hk hkN hj ω
  have hpos : 0 ≤ o.proxDisplacement (k*η) (W (s+j) ω) := by
    rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hk) hη)]; positivity
  unfold scaledResidual scaledTracking
  apply (div_le_iff₀ (mul_pos hη hk')).mpr
  field_simp
  have h₁ := mul_le_mul_of_nonneg_left hroot hpos
  have h₂ := mul_le_mul_of_nonneg_right hbase (show 0 ≤ 7*sqrt (k:ℝ) by positivity)
  rw [mul_comm η (N:ℝ)]
  nlinarith only [h₁,h₂]

theorem orbit_diss_path (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (s : ℕ) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    ∃ l : ℕ, lookSpan m l ≤ N ∧ N < lookSpan m (l+1) ∧
      ∀ ω, scaledResidual o η m (W (s+(N-m)) ω) ≤
        ∑ j ∈ Finset.range l, (1/2:ℝ)^j *
          (6*scaledTracking o hη W (s+(N-lookSpan m (j+1))) (lookLag m (j+1)) ω) +
        (1/2:ℝ)^l * (7*(4*scaledResidual o η N (W s ω)+scaledTracking o hη W s N ω)) := by
  obtain ⟨l, hlN,hNl,hkN,hNk⟩ := exists_lookback_terminal hm hmN
  refine ⟨l,hlN,hNl,?_⟩
  intro ω
  let v (j) := s+(N-lookSpan m j)
  let R (j) := scaledResidual o η (lookLag m j) (W (v j) ω)
  let e (j) := 6*scaledTracking o hη W (v (j+1)) (lookLag m (j+1)) ω
  have hk (j) : 0 < lookLag m j := Nat.mul_pos (by positivity) hm
  have hback (j) (hj : j < l) : R j ≤ e j+(1/2)*R (j+1) := by
    have hspan := (lookSpan_mono m (show j+1 ≤ l from hj)).trans hlN
    have hdate : v (j+1)+36*lookLag m j = v j := by
      dsimp [v]
      rw [lookSpan,lookLag_succ] at hspan ⊢
      omega
    have hh := normalized_lookback36 o hη W (v (j+1)) (hk j) ω
    rw [hdate, ← lookLag_succ] at hh
    exact hh
  have hu := lookback_unwind R e l hback
  have hb := terminal_lookback_residual o hη W s (hk l) hkN hNk (Nat.sub_le N (lookSpan m l)) ω
  have hRn : R 0 = scaledResidual o η m (W (s+(N-m)) ω) := by simp [R,v,lookSpan,lookLag]
  rw [← hRn]
  exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity)) _)

end LastIterate
