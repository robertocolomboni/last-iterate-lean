module

public import LastIterate.Forecast.Support

/-! The terminal forecast V, and its deterministic change up to a checkpoint. -/

public section
namespace LastIterate
open Set Real
open MeasureTheory ProbabilityTheory

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

@[expose] noncomputable def forecastValue (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (n s : ℕ) (ω : Ω) : ℝ :=
  excessRisk H μ loss (o.orbit η hη (W s ω) (n-s)) / η

@[expose] noncomputable def forecastVariation (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (n s h : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (h+1)).sup' Finset.nonempty_range_add_one
    (fun i ↦ |forecastValue o hη W n (s+i) ω - forecastValue o hη W n s ω|)

@[expose] noncomputable def midpointSlope (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (N : ℕ) (x : H) : ℝ :=
  sqrt N * supportSlope H (populationRisk μ loss) (o.orbit η hη x (N/2))

theorem ProxObjective.orbit_value_comparison {F : E → ℝ} (o : ProxObjective H F)
    (hη : 0 < η) {k : ℕ} (hk : 0 < k) {u y : E} (hu : u ∈ H) (hy : y ∈ H)
    {D : ℝ} (hd : ‖u-y‖ ≤ D) :
    |F (o.orbit η hη u k) - F (o.orbit η hη y k)| ≤
      3 * (supportSlope H F y + D/(k*η)) * D := by
  let t := (k:ℝ)*η
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr hk) hη
  have hD := (norm_nonneg _).trans hd
  obtain ⟨g,hg,hn⟩ := o.exists_minimal_support hy
  have hs : 0 ≤ supportSlope H F y := hn ▸ norm_nonneg _
  have hrat := div_nonneg hD ht.le
  have hR := (o.proxDisplacement_le_add_dist ht u y).trans
    (add_le_add (o.proxDisplacement_le_slope ht hy hg) hd)
  have hSu := (o.orbit_est hη hu hk).2.2
  rw [← o.proxDisplacement_eq ht] at hSu
  have hSu' : supportSlope H F (o.orbit η hη u k) ≤ 3*(supportSlope H F y + D/t) := by
    refine hSu.trans ((div_le_iff₀ ht).mpr ?_)
    have h3 := mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 3)
    change 3*o.proxDisplacement t u ≤ _
    convert h3 using 1
    field_simp [ht.ne']
  have hSy := o.orbit_slope_le hη hy k
  have hdist := (o.orbit_contraction hη u y k).trans hd
  have hUa := (o.orbit_run hη hu k).feasible k le_rfl
  have hYa := (o.orbit_run hη hy k).feasible k le_rfl
  have hC : 0 ≤ 3*(supportSlope H F y + D/t) := by positivity
  apply abs_le.mpr
  constructor
  · have hh := o.value_sub_le_slope hYa hUa
    rw [norm_sub_rev] at hh
    have hm := mul_le_mul (hSy.trans (by linarith only [hs,hrat] :
      supportSlope H F y ≤ 3*(supportSlope H F y + D/t))) hdist (norm_nonneg _) hC
    linarith only [hh,hm]
  · exact (o.value_sub_le_slope hUa hYa).trans (mul_le_mul hSu' hdist (norm_nonneg _) hC)

/-- Sharper local form of (orbit:checkpoint): it uses tracking only through
h rather than through the full remaining horizon. Same calendar horizon n
for every forecast in the maximum. -/
theorem forecast_checkpoint_raw (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (s h : ℕ) {k : ℕ} (hk : 0 < k) (ω : Ω) :
    let D := trackingError o hη W s h ω
    let y := o.orbit η hη (W s ω) h
    let L := supportSlope H (populationRisk μ loss) y
    forecastVariation o hη W (s+h+k) s h ω ≤ 3*(L+D/(k*η))*D/η ∧
    o.proxDisplacement (k*η) (W (s+h) ω) ≤ (k*η)*L + D := by
  intro D y L
  have ht := mul_pos (Nat.cast_pos.mpr hk : 0 < (k:ℝ)) hη
  have hy := (o.orbit_run hη (W s ω).2 h).feasible h le_rfl
  obtain ⟨g,hg,_⟩ := o.exists_minimal_support hy
  have herr {i : ℕ} (hi : i ≤ h) :
      ‖(W (s+i) ω:E) - o.orbit η hη (W s ω) i‖ ≤ D :=
    (trackingError_ge_iff o hη W _ _ _ _).mpr ⟨i,hi,le_rfl⟩
  constructor
  · apply Finset.sup'_le
    intro i hi
    have hi' : i ≤ h := by simpa using hi
    let u := o.orbit η hη (W (s+i) ω) (h-i)
    have hu := (o.orbit_run hη (W (s+i) ω).2 (h-i)).feasible (h-i) le_rfl
    have hd := (o.orbit_contraction hη (W (s+i) ω) (o.orbit η hη (W s ω) i) (h-i)).trans (herr hi')
    rw [o.orbit_shift, Nat.add_sub_of_le hi'] at hd
    have hh := o.orbit_value_comparison hη hk hu hy hd
    rw [o.orbit_shift, o.orbit_shift] at hh
    dsimp only [forecastValue,excessRisk]
    rw [show s+h+k-(s+i) = h-i+k by omega,show s+h+k-s = h+k by omega,
      ← sub_div, sub_sub_sub_cancel_right, abs_div,abs_of_pos hη]
    exact div_le_div_of_nonneg_right hh hη.le
  · exact (o.proxDisplacement_le_add_dist ht _ _).trans
      (add_le_add (o.proxDisplacement_le_slope ht hy hg) (herr le_rfl))

/-- Eq. (orbit:checkpoint) in its normalized units, including h=0. -/
theorem forecast_checkpoint (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (s : ℕ) {N h : ℕ} (hh : h < N) (ω : Ω) :
    let k := N-h
    let e := scaledTracking o hη W s N ω
    let L := supportSlope H (populationRisk μ loss) (o.orbit η hη (W s ω) h)
    forecastVariation o hη W (s+N) s h ω ≤ 3*(L*sqrt N*e + ((N:ℝ)/k)*e^2) ∧
    scaledResidual o η k (W (s+h) ω) ≤ sqrt k*L + sqrt ((N:ℝ)/k)*e := by
  intro k e L
  have hk : 0 < k := by dsimp [k];omega
  have hN : 0 < N := by omega
  have ha := sqrt_pos.mpr (Nat.cast_pos.mpr hN : 0 < (N:ℝ))
  have hb := sqrt_pos.mpr (Nat.cast_pos.mpr hk : 0 < (k:ℝ))
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hsum : s+h+k=s+N := by dsimp [k];omega
  let D := trackingError o hη W s N ω
  let d := trackingError o hη W s h ω
  have hD : 0 ≤ D :=
    (trackingError_ge_iff o hη W s N ω _).mpr ⟨0,Nat.zero_le _,norm_nonneg _⟩
  have hd : 0 ≤ d :=
    (trackingError_ge_iff o hη W s h ω _).mpr ⟨0,Nat.zero_le _,norm_nonneg _⟩
  have hdist : d ≤ D := by
    apply Finset.sup'_le
    intro i hi
    exact (trackingError_ge_iff o hη W s N ω _).mpr ⟨i,(show i≤h by simpa using hi).trans hh.le,le_rfl⟩
  have h₁₂ := forecast_checkpoint_raw o hη W s h hk ω
  change forecastVariation o hη W (s+h+k) s h ω ≤ 3*(L+d/(k*η))*d/η ∧
    o.proxDisplacement (k*η) (W (s+h) ω) ≤ k*η*L+d at h₁₂
  rw [hsum] at h₁₂
  have hL : 0 ≤ L := Metric.infDist_nonneg
  have he : D = η*sqrt N*e := by dsimp [e,scaledTracking,D]; field_simp
  constructor
  · refine h₁₂.1.trans ?_
    calc
      _ ≤ 3*(L+D/(k*η))*D/η := by gcongr
      _ = _ := by
        rw [he]
        field_simp [hk'.ne',hη.ne']
        nlinarith only [congrArg (fun x : ℝ ↦ e^2*x) (sq_sqrt (Nat.cast_nonneg N))]
  · apply (div_le_iff₀ (mul_pos hη hb)).mpr
    have hb' := sq_sqrt (Nat.cast_nonneg k (α := ℝ))
    refine h₁₂.2.trans ((add_le_add_right hdist _).trans_eq ?_)
    rw [sqrt_div (Nat.cast_nonneg N),he]
    field_simp [hb.ne']
    ring_nf
    simp only [hb']
    ring

end LastIterate
