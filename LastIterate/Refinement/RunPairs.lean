module
public import LastIterate.Refinement.ConditionalCost
import all LastIterate.Averages
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.


 -/
public section
namespace LastIterate.Refinement
open Set Real Finset MeasureTheory Filter ProbabilityTheory
open scoped BigOperators RealInnerProductSpace Classical
variable {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ}
theorem moreau_antitone (o : ProxObjective H F) {a b : ℝ} (ha : 0<a) (hab : a≤b) (x : Euc d) :
    moreau o b (ha.trans_le hab) x≤moreau o a ha x := by
  apply (moreau_test o (ha.trans_le hab) x (o.prox_spec ha x).1).trans
  rw [moreau,o.proxDisplacement_eq ha]
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {n : ℕ} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
theorem run_original_pairs (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hc : Convex ℝ H) (hcl : IsClosed H)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : GridRecords (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w N,N∈J.grid (mΩ:=mΩ) s w → τ w≤s) (hsep : ∀ w,separated (J.live (mΩ:=mΩ) w))
    (cap : ℕ) (hcap : ∀ w,(J.live (mΩ:=mΩ) w).card≤cap) (K : ℝ) (hK : 0≤K) :
    let G := recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec
    let X := scaledPath η W
    let o := scaleObjective (p.proxObjective zero_le_one hc hcl) hη
    (∀ s N,0<N → ∀ᵐ w ∂P,N∈J.grid (mΩ:=mΩ) s w → P[fun v ↦ (rowRadius o X n N v)^2 | G s] w≤K*N) →
    P[fun w ↦ rowPairs (J.live (mΩ:=mΩ) w) (fun M N ↦ |⟪lagVector X n M w,lagResidual (mΩ:=mΩ) G P X n N w⟫|) |
      hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ 200*(81+13*K)*(cap:ℝ) := by
  intro G X o hrad
  let := mΩ
  let f := scaleRisk η (populationRisk μ loss)
  let h (N : ℕ) w := if hp : 0<N then moreau o ((N:ℝ)/8) (by positivity) (X n w) else 0
  let C := upperRowError o G P X n
  let E := lowerRowError G P X n
  have hlive w N (hh : N∈J.live w) : 0<N ∧ N≤n := ((J.mem_live w N).mp hh).1
  have hrow := run_population_rows run p hη hc hcl rec hrec hU hr hind
  have hma i (hi : i≤n) : Measurable[G i] (X i) := scaledPath_adapted run rec hrec hi
  have hm i (hi : i≤n) : Measurable (X i) := (hma i hi).mono (G.le _) le_rfl
  have hX i (hi : i≤n) : MemLp (X i) 2 P := scaledPath_memLp run hη hi
  have hξ i (hi : i<n) := scaled_noise_bound run hη ⟨i,hi⟩ G
  have hmem (w : Ω) (j : ℕ) : X j w∈scaleDomain η H := by simp [X,scaledPath,scaleDomain,smul_smul,hη.ne']
  have hbarmem (w) M (hp : 0<M) : GridRecords.meanStart X n M w∈scaleDomain η H := by
    have e := iterateAverage_mem o.convex.1 (show 0<(M+1)/2 by omega) (w:=fun j ↦ X (n-M+j) w)
      (fun j _ ↦ hmem w (n-M+j))
    simpa [iterateAverage,GridRecords.meanStart] using e
  apply J.conditional_original_pairs X hma hX hsep f (fun N _ ↦ rowWeight N) h C E
  · intro w N hN; have hp := (hlive w N hN).1; have hw := row_weight_bounds hp
    exact ⟨(by positivity : (0:ℝ)<N/2).trans_le hw.1,hw.2⟩
  · intro w N hN; exact (row_errors_nonneg o X w (hlive w N hN).1).1
  · intro w N hN; exact (row_errors_nonneg o X w (hlive w N hN).1).2
  · intro w M hM N hN ht
    simp only [h,dite_eq_left (hlive w M hM).1,dite_eq_left (hlive w N hN).1]
    exact moreau_antitone o (by positivity [show 0<N from (hlive w N hN).1]) (by gcongr) _
  · filter_upwards [hrow] with w hw; intro M hM
    have hM' := hlive w M hM
    simpa [h,hM'.1,C,f,X,G,o] using (hw M hM'.1 hM'.2).1
  · filter_upwards [hrow] with w hw; intro M hM N hN _
    have hN' := hlive w N hN
    simpa [h,hN'.1,E,f,X,G,o] using (hw N hN'.1 hN'.2).2 _ (hbarmem w M (hlive w M hM).1)
  · intro N hN
    obtain ⟨h1,h2⟩ := row_errors_integrable o X hm hX hξ (Finset.mem_Icc.mp hN).1 (Finset.mem_Icc.mp hN).2
    exact h1.add h2
  · exact hstart
  · positivity
  · exact hcap
  · intro N hN s
    have hp : 0<N := (Finset.mem_Icc.mp hN).1
    by_cases hs : s+N≤n
    · filter_upwards [run_local_cost run hη o rec hrec hp hs,hrad s N hp] with w h1 h2
      intro hJ; have h3 := h2 hJ
      have hdiv := (div_le_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ)<N)).mpr h3
      exact h1.trans (by simp only [mul_div_assoc]; linarith only [hdiv])
    · exact .of_forall (fun w hw ↦ (hs (J.within_horizon s w N hw)).elim)
end LastIterate.Refinement
