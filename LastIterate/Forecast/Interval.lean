module

public import LastIterate.Forecast.Checkpoint

/-! Calendar-time jumps and a single interval of the forecast partition. -/

public section
namespace LastIterate
open Set Real MeasureTheory ProbabilityTheory

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

theorem forecastValue_terminal (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    forecastValue o hη W n n ω = excessRisk H μ loss (W n ω)/η := by simp [forecastValue]

section Jump
variable [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure P] [BorelSpace E] in
theorem FiniteSampleRun.forecast_jump
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∀ i < n, |forecastValue o hη W n (i+1) ω - forecastValue o hη W n i ω| ≤ 2 := by
  filter_upwards [run.steps] with ω hrun
  intro i hi
  let x := (W i ω:E)
  let y := (W (i+1) ω:E)
  let k := n-(i+1)
  have hS := hrun.motion hη.le (by norm_num) hi (W i ω).2
  have hT := o.feasibleOrbit_step_le hη (by norm_num : (0:ℝ) ≤ 1)
    (fun _ hx _ hy ↦ p.abs_risk_sub_le hx hy) 0 (W i ω)
  change ‖y-x‖ ≤ η*1 at hS
  change ‖o.orbit η hη x 1-x‖ ≤ η*1 at hT
  have hd := norm_sub_le_norm_sub_add_norm_sub y x (o.orbit η hη x 1)
  rw [norm_sub_rev x (o.orbit η hη x 1)] at hd
  have h := o.orbit_contraction hη y (o.orbit η hη x 1) k
  rw [o.orbit_shift] at h
  have hh := p.abs_risk_sub_le ((o.orbit_run hη (W (i+1) ω).2 k).feasible _ le_rfl)
    ((o.orbit_run hη (W i ω).2 (1+k)).feasible _ le_rfl)
  change |populationRisk μ loss (o.orbit η hη y k) - populationRisk μ loss (o.orbit η hη x (1+k))|
    ≤ 1*‖o.orbit η hη y k-o.orbit η hη x (1+k)‖ at hh
  dsimp only [forecastValue,excessRisk]
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hη,div_le_iff₀ hη,
    show n-i = 1+k by dsimp [k]; omega]
  change |populationRisk μ loss (o.orbit η hη y k) - populationRisk μ loss (o.orbit η hη x (1+k))| ≤ _
  linarith only [hh,h,hS,hT,hd]
end Jump

/-- Unnormalized segment bound free of a 1/h singularity when the last
partition step is short. D tracks through the segment only. -/
theorem forecast_interval_raw (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (s h : ℕ) {k : ℕ} (hk : 0 < k) (ω : Ω) :
    let N := h+k
    let D := trackingError o hη W s h ω
    let R := o.proxDisplacement (N*η) (W s ω)
    forecastVariation o hη W (s+N) s h ω ≤ 12*(R+D)*D/(k*η)/η := by
  intro N D R
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hN : 0 < N := by dsimp [N];omega
  have ht := mul_pos (Nat.cast_pos.mpr hN : 0 < (N:ℝ)) hη
  have hR : 0 ≤ R := by dsimp [R]; rw [o.proxDisplacement_eq ht];positivity
  have hD : 0 ≤ D := (trackingError_ge_iff o hη W _ _ _ _).mpr ⟨0,Nat.zero_le _,norm_nonneg _⟩
  apply Finset.sup'_le
  intro i hi
  have hi' : i ≤ h := by simpa using hi
  let j := N-i
  have hak : k ≤ j := by dsimp [j,N];omega
  have hj := hk.trans_le hak
  have htj := mul_pos (Nat.cast_pos.mpr hj : 0 < (j:ℝ)) hη
  let x := (W s ω:E)
  let y := (W (s+i) ω:E)
  let Q := o.orbit η hη x
  let T := o.orbit η hη y j
  have he : ‖y-Q i‖ ≤ D := (trackingError_ge_iff o hη W _ _ _ _).mpr ⟨i,hi',le_rfl⟩
  have horb := (o.orbit_est hη (W s ω).2 hN).1 i (by dsimp [N];omega)
  rw [← o.proxDisplacement_eq ht] at horb
  change ‖Q i-x‖ ≤ 3*R at horb
  have hmov := norm_sub_le_norm_sub_add_norm_sub y (Q i) x
  have hmono := o.proxDisplacement_mono htj
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N i)) hη.le) x
  have hnew := o.proxDisplacement_le_add_dist htj y x
  have hsj := (o.orbit_est hη (W (s+i) ω).2 hj).2.2
  rw [← o.proxDisplacement_eq htj] at hsj
  have hso := (o.orbit_est hη (W s ω).2 hN).2.2
  rw [← o.proxDisplacement_eq ht] at hso
  let B := 12*(R+D)/(k*η)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnewR : o.proxDisplacement (j*η) y ≤ 4*R+D := by
    change o.proxDisplacement (j*η) x ≤ R at hmono
    linarith only [he,horb,hmov,hmono,hnew]
  have hSj : supportSlope H (populationRisk μ loss) T ≤ B := by
    refine hsj.trans ((div_le_div_of_nonneg_right (show 3*o.proxDisplacement (j*η) y ≤
      12*(R+D) by linarith only [hnewR,hD]) htj.le).trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hk' hη)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hak) hη.le)
  have hSo : supportSlope H (populationRisk μ loss) (Q N) ≤ B := by
    refine hso.trans ((div_le_div_of_nonneg_right (show 3*R ≤ 12*(R+D) by linarith) ht.le).trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hk' hη)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by dsimp [N];omega)) hη.le)
  have hdist := (o.orbit_contraction hη y (Q i) j).trans he
  change ‖T-o.orbit η hη (o.orbit η hη x i) j‖ ≤ D at hdist
  rw [o.orbit_shift,show i+j=N by dsimp [j,N];omega] at hdist
  have hT := (o.orbit_run hη (W (s+i) ω).2 j).feasible _ le_rfl
  have hQ := (o.orbit_run hη (W s ω).2 N).feasible _ le_rfl
  have hab : |populationRisk μ loss T-populationRisk μ loss (Q N)| ≤ B*D := by
    apply abs_le.mpr
    constructor
    · have hb := o.value_sub_le_slope hQ hT
      change populationRisk μ loss (Q N)-populationRisk μ loss T ≤ _*‖Q N-T‖ at hb
      rw [norm_sub_rev] at hb
      have hh := mul_le_mul hSo hdist (norm_nonneg _) hB
      linarith only [hh,hb]
    · exact (o.value_sub_le_slope hT hQ).trans (mul_le_mul hSj hdist (norm_nonneg _) hB)
  dsimp only [forecastValue,excessRisk]
  rw [show s+N-(s+i) = j by dsimp [j,N];omega,show s+N-s=N by omega,
    ← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hη]
  exact (div_le_div_of_nonneg_right hab hη.le).trans_eq (by dsimp [B];ring)

@[expose] noncomputable def intervalError (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (s h N : ℕ) (ω : Ω) : ℝ :=
  trackingError o hη W s h ω / (η*sqrt N)

theorem forecast_interval_variation (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (s : ℕ) {k N : ℕ} (hk : 0 < k) (hkN : k ≤ N) (hsize : N ≤ 512*k) (ω : Ω) :
    let e := intervalError o hη W s (N-k) N ω
    let ρ := scaledResidual o η N (W s ω)
    forecastVariation o hη W (s+N) s (N-k) ω ≤ 6144*(ρ*e + e^2) := by
  intro e ρ
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have ha := sqrt_pos.mpr (Nat.cast_pos.mpr (hk.trans_le hkN) : 0 < (N:ℝ))
  let D := trackingError o hη W s (N-k) ω
  let R := o.proxDisplacement (N*η) (W s ω)
  have hD : 0 ≤ D := (trackingError_ge_iff o hη W _ _ _ _).mpr ⟨0,Nat.zero_le _,norm_nonneg _⟩
  have hR : 0 ≤ R := by
    dsimp [R];rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr (hk.trans_le hkN)) hη)];positivity
  have he : D=η*sqrt N*e := by dsimp [e,intervalError,D];field_simp
  have hr : R=η*sqrt N*ρ := by dsimp [ρ,scaledResidual,R];field_simp
  have hp : 0 ≤ ρ*e+e^2 := by
    have he' : 0 ≤ e := div_nonneg hD (mul_pos hη ha).le
    have hr' : 0 ≤ ρ := div_nonneg hR (mul_pos hη ha).le
    positivity
  have hh := forecast_interval_raw o hη W s (N-k) hk ω
  simp only [Nat.sub_add_cancel hkN] at hh
  change forecastVariation o hη W (s+N) s (N-k) ω ≤ 12*(R+D)*D/(k*η)/η at hh
  refine hh.trans ?_
  calc
    _ = 12*((N:ℝ)/k)*(ρ*e+e^2) := by
      rw [he,hr]
      field_simp [hη.ne',hk'.ne']
      ring_nf
      rw [sq_sqrt (Nat.cast_nonneg N)]
      ring
    _ ≤ _ := by
      have hratio : (N:ℝ)/k ≤ 512 := (div_le_iff₀ hk').mpr (by exact_mod_cast hsize)
      exact mul_le_mul_of_nonneg_right (by linarith only [hratio]) hp

/-- Nonfinal intervals retain at most half their initial normalized residual.
Only the segment itself is tracked, with error divided by η√N. -/
theorem forecast_interval_contract (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (s : ℕ) {k N : ℕ} (hk : 0 < k) (hlo : 128*k ≤ N) (hhi : N ≤ 256*k)
    (ω : Ω) :
    scaledResidual o η k (W (s+(N-k)) ω) ≤ 16*intervalError o hη W s (N-k) N ω +
      (1/2)*scaledResidual o η N (W s ω) := by
  let h := N-k
  have hh : 0 < h := by dsimp [h];omega
  have hN : 0 < N := by omega
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have ha := sqrt_pos.mpr (Nat.cast_pos.mpr hN : 0 < (N:ℝ))
  have hb := sqrt_pos.mpr hk'
  let R := o.proxDisplacement (N*η) (W s ω)
  let D := trackingError o hη W s h ω
  let ρ := scaledResidual o η N (W s ω)
  let e := intervalError o hη W s h N ω
  have he : D=η*sqrt N*e := by dsimp [e,intervalError,D];field_simp
  have hr : R=η*sqrt N*ρ := by dsimp [ρ,scaledResidual,R];field_simp
  have hD : 0 ≤ D := (trackingError_ge_iff o hη W _ _ _ _).mpr ⟨0,Nat.zero_le _,norm_nonneg _⟩
  have hR : 0 ≤ R := by
    dsimp [R];rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hN) hη)];positivity
  have herr : ‖(W (s+h) ω:E)-o.orbit η hη (W s ω) h‖ ≤ D :=
    (trackingError_ge_iff o hη W _ _ _ _).mpr ⟨h,le_rfl,le_rfl⟩
  have hdisp := o.proxDisplacement_le_add_dist (mul_pos hk' hη) (W (s+h) ω)
    (o.orbit η hη (W s ω) h)
  have hs := o.short_residual_at_orbit hη (W s ω).2 hh hk
  have hm := o.proxDisplacement_mono (mul_pos hh' hη)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) hη.le) (W s ω)
  have hstart := (hdisp.trans (add_le_add hs herr)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*(k:ℝ)/h)) D)
  have hroot : sqrt N ≤ 16*sqrt k := by
    have heq : sqrt ((256:ℝ)*k) = 16*sqrt k := by
      rw [sqrt_mul (by norm_num),show (256:ℝ) = 16^2 by norm_num,sqrt_sq (by norm_num)]
    rw [← heq]
    exact sqrt_le_sqrt (by exact_mod_cast hhi)
  have hcoef : 3*(k:ℝ)/h ≤ 1/32 := by
    apply (div_le_iff₀ hh').mpr
    have h96 : 96*k ≤ h := by dsimp [h];omega
    have hx : 96*(k:ℝ) ≤ h := by exact_mod_cast h96
    linarith
  have hp : 0 ≤ e := div_nonneg hD (mul_pos hη ha).le
  have hp' : 0 ≤ ρ := div_nonneg hR (mul_pos hη ha).le
  apply (div_le_iff₀ (mul_pos hη hb)).mpr
  refine hstart.trans ?_
  change (3*(k:ℝ)/h)*R+D ≤ (16*e+(1/2)*ρ)*(η*sqrt k)
  calc
    _ ≤ (1/32)*R+D := add_le_add_left (mul_le_mul_of_nonneg_right hcoef hR) D
    _ = (ρ/32+e)*η*sqrt N := by rw [he,hr];ring
    _ ≤ (ρ/32+e)*η*(16*sqrt k) := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by ring

end LastIterate
