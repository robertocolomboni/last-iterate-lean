module
public import LastIterate.Refined.DyadicGrid
public import LastIterate.Refined.EnvelopeVariation
public import LastIterate.Cross.PanelMotion

/-! The dyadic union estimate valid on a predictable opening, with the
same epsilon allocation as the calibrated refined-protocol budget. -/
@[expose] public section
namespace LastIterate.Refined
open Set Filter Real MeasureTheory ProbabilityTheory Panel Cross Refinement
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ}
    {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem window_envelope_good (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s N a b : ℕ} (hab : a≤b) (hn : s+N=n) (hhalf : 2*2^b≤N) {L z u v : ℝ}
    (hu : 2≤u) (hz : 0≤z) (hzL : z≤L) (hv : 0≤v) (hjL : 2^b≤largeLag N L)
    (I : Set Ω) (hI : MeasurableSet[run.filtration s] I) (hstart : ∀w∈I,midpointSlope o hη N (W s w)≤z)
    (hcost : exp 1*(10^12*forecastCost N (2^b) u z)≤v/12)
    (hsmall : 2*(4*(8*(exp 1*4380000)))^2*u≤v/12) :
    let K := exp 1*4380000
    let J := 2^b
    let t := 2^a
    ∃ B : Set Ω,MeasurableSet B ∧ CondSmall P (run.filtration s) B
      ((1+log ((2:ℝ)^b/2^a)/log 2)*exp (-u)+exp (-u)) ∧ ∀w∈I,w∉B →
      forecastVariation o hη W n s (n-s-t) w≤v/4+(terminalEnvelope o hη W n t w-terminalEnvelope o hη W n J w) ∧
      panelMotion o η W (n-J) J w≤K*η*sqrt (J*u) := by
  intro K J t
  let T := Finset.Icc a b
  let D i := I∩{w | K*η*sqrt ((2^i:ℕ)*u)≤panelMotion o η W (n-2^i) (2^i) w}
  let E := I∩{w | exp 1*(10^12*forecastCost N J u z)≤forecastVariation o hη W n s (N-J) w}
  have hJ : 0<J := pow_pos (by decide) _
  have ht : 0<t := pow_pos (by decide) _
  have hTJ : t≤J := Nat.pow_le_pow_right (by decide) hab
  have hJN : 2*J≤N := hhalf
  have hI' := run.filtration.le _ _ hI
  have hT i (hi : i∈T) : 2^i≤J := Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp hi).2
  have hm i (hi : i∈T) : MeasurableSet (D i) := by
    have hj : 0<2^i := pow_pos (by decide) _
    have hh := hT i hi
    exact hI'.inter (measurableSet_le measurable_const ((panelMotion_measurable run o hη hj
      (by omega : n-2^i+2^i≤n)).mono (run.filtration.le _) le_rfl))
  have hD i (hi : i∈T) : CondSmall P (run.filtration s) (D i) (exp (-u)) :=
    panel_motion_failure run p o hη hhalf hn hu (hz.trans hzL) hjL hI (fun w hw ↦ (hstart w hw).trans hzL)
      (pow_pos (by decide) i) (hT i hi)
  have hE : MeasurableSet E := hI'.inter (measurableSet_le measurable_const
    (run.forecastVariation_measurable p o hη n (s := s) (h := N-J) (by omega)))
  have hEb : CondSmall P (run.filtration s) E (exp (-u)) := by
    simpa only [E,CondSmall,show (10:ℝ)^12=1000000000000 by norm_num] using
      variation_failure run p o hη hJ (by omega) hn hu hz hI hstart
  let Δ := ⋃ i∈T,D i
  have hΔ : MeasurableSet Δ := T.measurableSet_biUnion hm
  have hΔb := CondSmall.finUnion T D (fun _ ↦ exp (-u)) hm hD
  have hcard := (dyadic_grid hab).2
  refine ⟨Δ∪E,hΔ.union hE,?_,?_⟩
  · simpa only [Finset.sum_const,nsmul_eq_mul,T,hcard] using CondSmall.union hΔ hE hΔb hEb
  · intro w hw hnot
    have HD i (hi : i∈T) : panelMotion o η W (n-2^i) (2^i) w≤K*η*sqrt ((2^i:ℕ)*u) := by
      apply le_of_lt
      apply lt_of_not_ge
      exact fun h ↦ hnot (Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hw,h⟩⟩))
    have HJ := HD b (Finset.mem_Icc.mpr ⟨hab,le_rfl⟩)
    refine ⟨variation_by_envelopes o hη W ht hTJ (by omega) hv hsmall w ?_ ?_,HJ⟩
    · rw [show n-s=N by omega]
      apply le_trans _ hcost
      exact le_of_lt (lt_of_not_ge (fun h ↦ hnot (Or.inr ⟨hw,h⟩)))
    · intro j hlj hjk
      obtain ⟨i,hi,hji,hij⟩ := (dyadic_grid hab).1 j hlj hjk
      have hiJ := hT i hi
      have hall := dyadic_subwindow o hη W (ht.trans_le hlj) hji hij (by omega) (show 0≤K by dsimp [K];positivity) w (HD i hi)
      exact forecast_envelope_error o hη W (ht.trans_le hlj) (by omega) (by positivity) (by linarith) w hall

end LastIterate.Refined
