module

public import LastIterate.Cross.BadStarts
public import LastIterate.Cross.Dates

/-! The last k updates, including k=n, never require opening a comparison.
Bound the actual positive terminal increment by Markov and orbit:cut. -/

public section
namespace LastIterate
open Set Real MeasureTheory Filter Cross

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {n : ℕ} {seed : InitialInformation Ω} {W : ℕ → Ω → H}
    {samples : ℕ → Ω → Z} {x₀ : H}

theorem cutoffCost_le_simple {η v : ℝ} {k n : ℕ} (hη : 0<η) (hv : 0≤v) (hk : 0<k) (hkn : k≤n) :
    cutoffCost η v k n≤1+log k+2*v+(2/(η*sqrt n))^2 := by
  let A := 2/(η*sqrt n)
  have hA : 0≤A := by dsimp [A];positivity
  have hr : ((k:ℝ)/n)^lookBeta≤1 := rpow_le_one (by positivity)
    ((div_le_one (Nat.cast_pos.mpr (hk.trans_le hkn))).mpr (Nat.cast_le.mpr hkn)) lookBeta_pos.le
  have h₁ := mul_le_mul_of_nonneg_left hr (sqrt_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hA
  change 1+log k+v+sqrt v*((k:ℝ)/n)^lookBeta*A≤1+log k+2*v+A^2
  nlinarith only [h₂,sq_nonneg (sqrt v-A),sq_sqrt hv,sq_nonneg A,hv]

theorem FiniteSampleRun.cut_failure (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hconv : Convex ℝ H) (hclosed : IsClosed H)
    (hη : 0<η) (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) {k : ℕ} (hk : 0<k) (hn : k≤n)
    {L v : ℝ} (hv : 2≤v) (hL : 0<L)
    (hcal : 1600000000000000*(1+log k+2*v+(2/(η*sqrt n))^2)≤L) :
    let o := p.proxObjective (by norm_num) hconv hclosed
    let V := forecastValue o hη W n
    P.real {w | L/2<max (V n w-V (n-k) w) 0} ≤ exp (-v) := by
  intro o V
  let S := fun w ↦ max (V n w-V (n-k) w) 0
  have hv' : 0<v := by linarith
  have hV s (hs : s≤n) : Measurable (V s) := (run.forecastValue_adapted p o hη hs n).mono (run.filtration.le _) le_rfl
  have hS : Measurable S := ((hV n le_rfl).sub (hV (n-k) (Nat.sub_le ..))).max measurable_const
  have hcap : ∀ᵐ w ∂P,S w≤2*n := by
    filter_upwards [run.forecastVariation_cap p o hη] with w hx
    have h := hx (n-k) k (by omega)
    have hh := Finset.le_sup' (fun i ↦ |V (n-k+i) w-V (n-k) w|) (s := Finset.range (k+1)) (b := k) (by simp)
    rw [Nat.sub_add_cancel hn] at hh
    have habs := hh.trans h
    exact max_le ((le_abs_self _).trans habs) (by positivity)
  have h₀ w : 0≤S w := le_max_right ..
  have hI := integrable_bounded_rpow hS h₀ hcap hv'.le
  have hnorm := run.orbit_cut p hconv hclosed hη hdiam hk hn v hv
  change (∫ w, (S w)^v ∂P)^(v⁻¹)≤_ at hnorm
  have hsum := cutoffCost_le_simple hη hv'.le hk hn
  have hval : (∫ w, (S w)^v ∂P)^(v⁻¹)≤L/2/4 := by linarith only [hnorm,hcal,hsum]
  have hpow := (rpow_inv_le_iff_of_pos (integral_nonneg fun w ↦ rpow_nonneg (h₀ w) _) (by positivity) hv').mp hval
  exact (measureReal_mono (μ := P) (show {w | L/2<S w}⊆{w | L/2≤S w} from fun w hw ↦ (show L/2<S w from hw).le)).trans
    (probReal_upper_of_quarter_moment h₀ hv' (by positivity) hI hpow)

omit mΩ in
/-- On every path, a small positive terminal increment and high final
value force each prescribed level to have crossed by the common deadline. -/
theorem Cross.all_first_crossed_of_small_terminal {V : ℕ → Ω → ℝ} {n k m : ℕ} (level : Fin m → ℝ)
    {L : ℝ} (hL : 0≤L) (hlev : ∀ i,level i≤3*L) {w : Ω} (hfin : 4*L<V n w)
    (hsmall : max (V n w-V (n-k) w) 0≤L/2) : ∀ i, firstCross V (n-k) (level i) w≤n-k := by
  intro i
  apply firstCross_le (Or.inr ⟨le_rfl,?_⟩)
  linarith only [hfin,(le_max_left ..).trans hsmall,hlev i,hL]

end LastIterate
