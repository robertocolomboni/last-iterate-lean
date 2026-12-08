module
public import LastIterate.Manuscript.MultiEnergy

/-! The newly boxed envelope-row lemma combines the actual population
support rows, their nonnegativity, conditional error budget, and fourth
moments on a selected opening cell. The result also allows arbitrary cells,
not just cells from an integer grid. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter ProbabilityTheory
open scoped RealInnerProductSpace Classical
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem envelope_row_on_cell (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hc : Convex ℝ H) (hcl : IsClosed H)
    (rec : ℕ→MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P) {s N : ℕ} (hp : 0<N) (hs : s+N≤n)
    (B : Set Ω) (K L : ℝ) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let f := scaleRisk η (populationRisk μ loss)
    let o := scaleObjective (p.proxObjective zero_le_one hc hcl) hη
    let C := upperRowError o G P X n N
    let E := lowerRowError G P X n N
    let v := lagVector X n N
    let m := noiseMean G P X n N
    let y := lagResidual G P X n N
    let h w := moreau o ((N:ℝ)/8) (by positivity) (X n w)
    (∀ᵐ w ∂P,w∈B →
      P[fun u ↦ (rowRadius o X n N u)^2 | G s] w≤K*N ∧
      P[fun u ↦ (rowRadius o X n N u)^4/(N:ℝ)^2 | G s] w≤L) →
    (∀ w,0≤C w ∧ 0≤E w) ∧
      (∀ᵐ w ∂P,f (GridRecords.meanStart X n N w)≤h w+C w ∧
        ∀ a∈scaleDomain η H,h w+⟪(sqrt N/rowWeight N) • y w,a-X n w⟫-E w≤f a) ∧
      (∀ᵐ w ∂P,w∈B → P[fun u ↦ C u+E u | G s] w≤200*(81+13*K) ∧
        P[fun u ↦ ‖v u‖^4 | G s] w≤16*L ∧
        P[fun u ↦ ‖m u‖^4 | G s] w≤80 ∧
        P[fun u ↦ ‖y u‖^4 | G s] w≤8*(80+16*L)) := by
  intro _ G X f o C E v m y h hm
  let := mΩ
  have hn : N≤n := by omega
  have hrow := run_population_rows run p hη hc hcl rec hrec hU hr hind
  have hnon (w : Ω) : 0≤C w ∧ 0≤E w := row_errors_nonneg o X w hp
  refine ⟨hnon,hrow.mono (fun w hw ↦ hw N hp hn),?_⟩
  have hma i (hi : i≤n) : Measurable[G i] (X i) := scaledPath_adapted run rec hrec hi
  have hmeas i (hi : i≤n) : Measurable (X i) := (hma i hi).mono (G.le _) le_rfl
  have hX i (hi : i≤n) : MemLp (X i) 2 P := scaledPath_memLp run hη hi
  have hξ i (hi : i<n) := scaled_noise_bound run hη ⟨i,hi⟩ G
  obtain ⟨hC,hE⟩ := row_errors_integrable o X hmeas hX hξ hp hn
  let T := terminalCost G P X n N+GridRecords.supportCost X n N
    (upperRowError o G P X n) (lowerRowError G P X n)
  have hiT : Integrable T P :=
    (terminalCost_integrable X hX hn).add
      ((((memLp_two_iff_integrable_sq_norm (lagVector_memLp X hX hn).aestronglyMeasurable).mp
        (lagVector_memLp X hX hn)).div_const 2).add ((hC.add hE).const_mul 6))
  have hle : (fun w ↦ C w+E w)≤ᵐ[P] T := .of_forall fun w ↦ by
    have hCE := add_nonneg (hnon w).1 (hnon w).2
    have hter : 0≤terminalCost G P X n N w := by dsimp [terminalCost];positivity
    change C w+E w≤terminalCost G P X n N w+(‖v w‖^2/2+6*(C w+E w))
    linarith only [hCE,hter,sq_nonneg ‖v w‖]
  have hmono := condExp_mono (m:=G s) (hC.add hE) hiT hle
  have hloc := run_local_cost run hη o rec hrec hp hs
  have hfour := opening_fourths run hη o rec hrec hp hs B L
    (radius_fourth_integrable run p hη (p.proxObjective zero_le_one hc hcl) hp hn)
    (hm.mono fun _ hh hB ↦ (hh hB).2)
  have hnmean := noise_fourth_at run hη rec hrec hp hs
  filter_upwards [hm,hmono,hloc,hfour.2.2,hnmean] with w hwm hmono hloc hfour hnmean hB
  have hrad := (hwm hB).1
  have hdiv := (div_le_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ)<N)).mpr hrad
  change P[T | G s] w≤200*(81+13*P[fun u ↦ (rowRadius o X n N u)^2 | G s] w/N) at hloc
  rw [mul_div_assoc] at hloc
  have hce : P[fun u ↦ C u+E u | G s] w≤200*(81+13*K) :=
    hmono.trans (hloc.trans (by linarith only [hdiv]))
  exact ⟨hce,(hfour hB).1,hnmean,(hfour hB).2⟩

end LastIterate.Refinement
