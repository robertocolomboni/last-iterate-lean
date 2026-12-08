module
public import LastIterate.Cross.FailureSum
public import LastIterate.Forecast.Midpoint

/-! Local conditional estimates aggregated on the genuine starting event,
rather than charged once per calendar date or against probability one. -/
@[expose] public section
namespace LastIterate.Refined
open Set Filter MeasureTheory ProbabilityTheory Real
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem weighted_failures {c : ℕ} (ℱ : Filtration ℕ mΩ) (τ : Ω → ℕ)
    (active fail : Fin (c+1) → Set Ω) (hact : ∀ i,MeasurableSet[ℱ i.val] (active i))
    (hdate : ∀ i w,w∈active i → τ w=i.val) (hm : ∀ i,MeasurableSet (fail i))
    {ε : ℝ} (ht : ∀ i, ∀ᵐ w ∂P,w∈active i → P[(fail i).indicator (fun _ ↦ (1:ℝ)) | ℱ i.val] w≤ε) :
    P.real (⋃ i,active i∩fail i)≤ε*P.real (⋃ i,active i) := by
  have hd : Pairwise (Function.onFun Disjoint active) := by
    intro i j hn
    apply disjoint_left.mpr
    intro w hi hj
    exact hn (Fin.ext ((hdate _ _ hi).symm.trans (hdate _ _ hj)))
  rw [measureReal_iUnion_fintype hd (fun i ↦ ℱ.le _ _ (hact i)),Finset.mul_sum]
  exact (measureReal_iUnion_fintype_le (μ := P) _).trans (Finset.sum_le_sum (fun i _ ↦
    Cross.probReal_masked_condExp (ℱ.le i.val) (hact i) (hm i) (ht i)))

theorem weighted_level_failures {m c : ℕ} (ℱ : Filtration ℕ mΩ) (τ : Fin m → Ω → ℕ)
    (active fail : Fin m → Fin (c+1) → Set Ω) (first : Set Ω)
    (hact : ∀ i j, MeasurableSet[ℱ j.val] (active i j))
    (hdate : ∀ i j w,w∈active i j → τ i w=j.val) (hm : ∀ i j,MeasurableSet (fail i j))
    (hf : ∀ i j,active i j⊆first) {ε : ℝ} (he : 0≤ε)
    (ht : ∀ i j, ∀ᵐ w ∂P,w∈active i j → P[(fail i j).indicator (fun _ ↦ (1:ℝ)) | ℱ j.val] w≤ε) :
    P.real (⋃ i,⋃ j,active i j∩fail i j)≤m*ε*P.real first := by
  have hh i := (weighted_failures ℱ (τ i) (active i) (fail i) (hact i) (hdate i) (hm i) (ht i)).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono (iUnion_subset (hf i))) he)
  refine (measureReal_iUnion_fintype_le (μ := P) _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hh i)

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
/-- Tracking around the full population orbit transports the starting
forecast into a terminal-risk lower bound. The slope in this formula is
at the midpoint, which need not be an interior point of H. -/
theorem terminal_lower_of_tracking (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) {s : ℕ} (hs : s≤n) {w : Ω}
    (ht : w∉trackingEvent o hη W s (n-s) 16) :
    forecastValue o hη W n s w - 16*midpointSlope o hη (n-s) (W s w)
      ≤ forecastValue o hη W n n w := by
  let N := n-s
  let q (i : ℕ) := o.orbit η hη (W s w) i
  have hq i : q i∈H := (o.orbit_run hη (W s w).2 i).feasible _ le_rfl
  have hd : ‖(W n w:E)-q N‖≤16*η*sqrt N := by
    apply le_of_lt
    apply lt_of_not_ge
    intro hn
    apply ht
    refine ⟨N,le_rfl,?_⟩
    simpa only [show s+N=n by dsimp [N];omega,ProxObjective.feasibleOrbit,q,N] using hn
  have hS : supportSlope H (populationRisk μ loss) (q N)≤supportSlope H (populationRisk μ loss) (q (N/2)) := by
    have h := o.orbit_slope_le hη (hq (N/2)) (N-N/2)
    dsimp only [q] at h
    simpa only [o.orbit_shift,show N/2+(N-N/2)=N by omega] using h
  have hV := o.value_sub_le_slope (hq N) (W n w).2
  rw [norm_sub_rev] at hV
  have hb := mul_le_mul hS hd (norm_nonneg _) Metric.infDist_nonneg
  rw [forecastValue_terminal]
  unfold forecastValue excessRisk midpointSlope
  apply sub_le_comm.mp
  rw [← sub_div,sub_sub_sub_cancel_right,div_le_iff₀ hη]
  change populationRisk μ loss (q N) - populationRisk μ loss (W n w) ≤
    16*(sqrt N*supportSlope H (populationRisk μ loss) (q (N/2)))*η
  linarith only [hV,hb]

/-- `first` is represented by disjoint genuine first-crossing cells; on
each such cell the opening knows its slope and its high forecast. -/
theorem first_open_probability
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {c : ℕ} (hc : c<n)
    (τ : Ω → ℕ) (I : Fin (c+1) → Set Ω) (hI : ∀ i, MeasurableSet[run.filtration i.val] (I i))
    (hdate : ∀ i w,w∈I i → τ w=i.val) {L z₀ : ℝ} (hz : 16*z₀≤L)
    (hV : ∀ i w,w∈I i → 2*L≤forecastValue o hη W n i.val w)
    (hS : ∀ i w,w∈I i → midpointSlope o hη (n-i.val) (W i.val w)≤z₀) :
    P.real (⋃ i,I i)≤2*P.real {w | L≤forecastValue o hη W n n w} := by
  let B (i : Fin (c+1)) := trackingEvent o hη W i.val (n-i.val) 16
  have hi (i : Fin (c+1)) : i.val<n := lt_of_le_of_lt (Nat.le_of_lt_succ i.2) hc
  have hsmall : exp (-(9/512:ℝ)*16^2)≤1/4 := by
    rw [show -(9/512:ℝ)*16^2= -(9/2) by norm_num,exp_neg]
    simpa using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4)
      (by linarith only [add_one_le_exp (9/2:ℝ)] : (4:ℝ)≤exp (9/2)))
  have hbad := weighted_failures run.filtration τ I B hI hdate
    (fun i ↦ run.trackingEvent_measurable o hη 16 (by have := hi i;omega))
    (ε := (1:ℝ)/4) (fun i ↦ by
      have hb := run.tracking_fixed_window p o hη (by norm_num : 4≤(16:ℝ))
        (s := i.val) (k := n-i.val) (by have := hi i;omega) (by have := hi i;omega)
      filter_upwards [hb] with w hw
      exact fun _ ↦ hw.trans hsmall)
  have hsub : (⋃ i,I i)⊆(⋃ i,I i∩B i)∪{w | L≤forecastValue o hη W n n w} := by
    intro w hw
    obtain ⟨i,hw⟩ := mem_iUnion.mp hw
    by_cases hh : w∈B i
    · exact Or.inl (mem_iUnion.mpr ⟨i,hw,hh⟩)
    · have h := terminal_lower_of_tracking o hη (hi i).le hh
      have hv := hV i w hw
      have hs := hS i w hw
      right
      change L≤forecastValue o hη W n n w
      linarith only [h,hv,hs,hz]
  have hh := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  linarith only [hh,hbad,measureReal_nonneg (μ := P) (s := ⋃ i,I i)]

end LastIterate.Refined
