module
public import LastIterate.Refinement.RunPairs
/-! Response-square and row-error charges from the actual run, with
the same conditional radius as the untruncated signed-pair estimate. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} {d n : ℕ} {H K : Set (Euc d)} {f : Euc d → ℝ} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem response_local (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (o : ProxObjective K f) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {s N : ℕ} (hp : 0<N) (hs : s+N≤n) :
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let C := upperRowError o G P X n
    let E := lowerRowError G P X n
    let Y w := ‖lagResidual G P X n N w‖^2+C N w+E N w
    ∀ᵐ w ∂P,P[Y | G s] w ≤ 162+800*(81+13*P[fun v ↦ (rowRadius o X n N v)^2 | G s] w/N) := by
  intro G X C E Y
  let M w := ‖noiseMean G P X n N w‖^4
  let T := terminalCost G P X n N+GridRecords.supportCost X n N C E
  let O : Ω → ℝ := fun _ ↦ 2
  have hn : N≤n := by omega
  have hm i (hi : i≤n) : Measurable (X i) := (scaledPath_adapted run rec hrec hi).mono (G.le i) le_rfl
  have hX i (hi : i≤n) : MemLp (X i) 2 P := scaledPath_memLp run hη hi
  have hξ i (hi : i<n) := scaled_noise_bound run hη ⟨i,hi⟩ G
  obtain ⟨hiC,hiE⟩ := row_errors_integrable o X hm hX hξ hp hn
  have hv := lagVector_memLp X hX hn
  have hy : MemLp (lagResidual G P X n N) 2 P := (noiseMean_memLp X hX hn).sub hv
  have sqint {V : Ω → Euc d} (hV : MemLp V 2 P) : Integrable (fun w ↦ ‖V w‖^2) P :=
    (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  have hiY : Integrable Y P := ((sqint hy).add hiC).add hiE
  have hiT : Integrable T P := (terminalCost_integrable X hX hn).add
    (((sqint hv).div_const 2).add ((hiC.add hiE).const_mul 6))
  have hiM : Integrable M P := (integrable_const ((2*n:ℝ)^4)).mono'
    (noise_norm4_measurable run hη rec hrec hn).aestronglyMeasurable ((noise_norm4_cap run hη rec hrec hn).mono
    (fun w hw ↦ by simpa [M,Real.norm_of_nonneg (by positivity : 0≤‖noiseMean G P X n N w‖^4)] using hw))
  have hO : Integrable O P := integrable_const 2
  have hV := ((hO.add (hiM.smul (2:ℝ))).add (hiT.smul (4:ℝ)))
  have hdom w : Y w≤ (O+(2:ℝ) • M+(4:ℝ) • T) w := by
    let m := noiseMean G P X n N w
    let v := lagVector X n N w
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le m v) 2
    have ht : 0≤terminalCost G P X n N w := by dsimp [terminalCost]; positivity
    obtain ⟨hc,he⟩ := row_errors_nonneg (G:=G) (P:=P) o X w hp
    change ‖m-v‖^2+C N w+E N w≤2+2*‖m‖^4+4*(terminalCost G P X n N w+(‖v‖^2/2+6*(C N w+E N w)))
    nlinarith only [h,sq_nonneg (‖m‖-‖v‖),sq_nonneg (‖m‖^2-1/2),ht,hc,he]
  have hce := condExp_mono (m:=G s) hiY hV (.of_forall hdom)
  filter_upwards [hce,condExp_add (hO.add (hiM.smul (2:ℝ))) (hiT.smul (4:ℝ)) (G s),
    condExp_add hO (hiM.smul (2:ℝ)) (G s),condExp_smul (μ:=P) (4:ℝ) T (G s),condExp_smul (μ:=P) (2:ℝ) M (G s),
    run_local_cost run hη o rec hrec hp hs,noise_fourth_at run hη rec hrec hp hs] with w h h1 h2 h3 h4 h5 h6
  change P[M | G s] w≤80 at h6
  change P[T | G s] w≤_ at h5
  rw [h1,Pi.add_apply,h2,Pi.add_apply,h3,Pi.smul_apply,smul_eq_mul,h4,Pi.smul_apply,smul_eq_mul,
    show P[O | G s]=O from condExp_const (G.le _) 2] at h
  change P[Y | G s] w≤2+2*P[M | G s] w+4*P[T | G s] w at h
  linarith only [h,h5,h6]

theorem stopped_response (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (o : ProxObjective K f) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    (J : GridRecords (recordFiltration run.filtration rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration run.filtration rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w N,N∈J.grid s w → τ w≤s) (cap : ℕ) (hcap : ∀ w,(J.live w).card≤cap)
    (L : ℝ) (hL : 0≤L) :
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let C := upperRowError o G P X n
    let E := lowerRowError G P X n
    (∀ s N,0<N → ∀ᵐ w ∂P,N∈J.grid s w → P[fun v ↦ (rowRadius o X n N v)^2 | G s] w≤L*N) →
    P[fun w ↦ ∑ N∈J.live w,(‖lagResidual G P X n N w‖^2+C N w+E N w) | hτ.measurableSpace]
      ≤ᵐ[P] fun _ ↦ (162+800*(81+13*L))*(cap:ℝ) := by
  intro G X C E hrad
  have hm i (hi : i≤n) : Measurable (X i) := (scaledPath_adapted run rec hrec hi).mono (G.le i) le_rfl
  have hX i (hi : i≤n) : MemLp (X i) 2 P := scaledPath_memLp run hη hi
  have hξ i (hi : i<n) := scaled_noise_bound run hη ⟨i,hi⟩ G
  apply J.stopped_opening_charge _ _ (by positivity) cap hcap τ hτ hstart
  · intro N hh
    obtain ⟨hp,hn⟩ := Finset.mem_Icc.mp hh
    obtain ⟨hC,hE⟩ := row_errors_integrable o X hm hX hξ hp hn
    have hy : MemLp (lagResidual G P X n N) 2 P := (noiseMean_memLp X hX hn).sub (lagVector_memLp X hX hn)
    exact (((memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp hy).add hC).add hE
  · intro N hh s
    have hp : 0<N := (Finset.mem_Icc.mp hh).1
    by_cases hs : s+N≤n
    · filter_upwards [response_local run hη o rec hrec hp hs,hrad s N hp] with w h h1
      intro hmem
      have hz := (div_le_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ)<N)).mpr (h1 hmem)
      exact h.trans (by simp only [mul_div_assoc]; linarith only [hz])
    · exact .of_forall fun w hh ↦ (hs (J.within_horizon s w N hh)).elim
end LastIterate.Refinement
