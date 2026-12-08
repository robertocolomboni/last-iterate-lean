module
public import LastIterate.Refinement.MatrixMean
public import LastIterate.Refinement.ResponseMass
/-! Conditional elliptic-potential charge on actual interval grids,
for the learner's original norm-truncated vectors. No original-pair,
response, matrix-energy, or predictability-of-the-final-order oracle. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem run_truncated_matrix_with_pairs (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hH : Convex ℝ H) (hcl : IsClosed H)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    (J : IntervalRecords (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    {R : ℕ} (hR : 2≤R) (hd : 0<d)
    (hc : ∀ w s t,s<t → ∀ l k l' k',J.pick (mΩ:=mΩ) s w=some (l,k) → J.pick (mΩ:=mΩ) t w=some (l',k') → 2*k'≤l)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,J.pick (mΩ:=mΩ) s w=some (l,k) → τ w≤s)
    (cap : ℕ) (hcap : ∀ w,((J.grids (mΩ:=mΩ) R hR).live (mΩ:=mΩ) w).card≤cap)
    (L : ℝ) (hL : 0≤L) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective (p.proxObjective zero_le_one hH hcl) hη
    let v := lagVector X n
    let y := lagResidual G P X n
    (∀ s N,0<N → ∀ᵐ w ∂P,N∈(J.grids R hR).grid s w → P[fun u ↦ (rowRadius o X n N u)^2 | G s] w≤L*N) →
    (P[fun w ↦ rowPairs ((J.grids R hR).live w) (fun M N ↦ |⟪v M w,y N w⟫|) |
      hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ 200*(81+13*L)*(cap:ℝ)) →
    P[fun w ↦ ∑ N∈J.children R w,|⟪truncate R (v (N*R^2) w),truncate R (y N w)⟫| | hτ.measurableSpace]
      ≤ᵐ[P] fun _ ↦ sqrt ((2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*((162+1000*(81+13*L))*(cap:ℝ))) := by
  intro _ G X o v y hrad hpairs
  let A := J.grids R hR
  let C := upperRowError o G P X n
  let E := lowerRowError G P X n
  let Y w := ∑ N∈A.live w,‖y N w‖^2
  let T w := ∑ N∈A.live w,(‖y N w‖^2+C N w+E N w)
  let D w := rowPairs (A.live w) (fun M N ↦ |⟪v M w,y N w⟫|)
  have hX i (hi : i≤n) : MemLp (X i) 2 P := scaledPath_memLp run hη hi
  have hv N (hh : N≤n) : MemLp (v N) 2 P := lagVector_memLp X hX hh
  have hy N (hh : N≤n) : MemLp (y N) 2 P := (noiseMean_memLp X hX hh).sub (hv _ hh)
  have hinit s w N (hh : N∈A.grid s w) : τ w≤s := by
    obtain ⟨l,k,hp,_⟩ := (J.mem_atDate R s N w).mp hh
    exact hstart s w l k hp
  have hresp := stopped_response run hη o rec hrec A τ hτ hinit cap hcap L hL hrad
  have hsqi N (hN : N≤n) : Integrable (fun w ↦ ‖y N w‖^2) P :=
    (memLp_two_iff_integrable_sq_norm (hy N hN).aestronglyMeasurable).mp (hy N hN)
  have hiY : Integrable Y P := A.live_integrable _ (fun N hh ↦ hsqi N (Finset.mem_Icc.mp hh).2)
  have hiD : Integrable D P := A.live_pair_integrable _ (fun N hN M hM ↦ inner_abs_integrable (hv M (Finset.mem_Icc.mp hM).2) (hy N (Finset.mem_Icc.mp hN).2))
  have hm i (hi : i≤n) : Measurable (X i) := (scaledPath_adapted run rec hrec hi).mono (G.le i) le_rfl
  have hξ i (hi : i<n) := scaled_noise_bound run hη ⟨i,hi⟩ G
  have hiT : Integrable T P := by
    apply A.live_integrable; intro N hh
    obtain ⟨hN,hn⟩ := Finset.mem_Icc.mp hh
    obtain ⟨hiC,hiE⟩ := row_errors_integrable o X hm hX hξ hN hn
    exact ((hsqi N hn).add hiC).add hiE
  have hmono : Y≤ᵐ[P] T := .of_forall (fun w ↦ sum_le_sum (fun N hh ↦ by
    obtain ⟨c,e⟩ := row_errors_nonneg (G:=G) (P:=P) o X w ((A.mem_live w N).mp hh).1.1
    exact (le_add_of_nonneg_right c).trans (le_add_of_nonneg_right e)))
  apply J.conditional_children_matrix hR hd hc v y hv hy cap hcap hτ.measurableSpace _
  filter_upwards [condExp_mono (m:=hτ.measurableSpace) hiY hiT hmono,hresp,hpairs,
    condExp_add hiY hiD hτ.measurableSpace] with w h1 h2 h3 h4
  change P[T | hτ.measurableSpace] w≤_ at h2
  change P[D | hτ.measurableSpace] w≤_ at h3
  change P[Y+D | hτ.measurableSpace] w≤_
  rw [h4,Pi.add_apply]; linarith only [h1,h2,h3]

/-- The original distinct-date form: derive its own pair bound. The
general multiple-selection proof instead supplies the full-union pair
bound restricted by nonnegativity to these endpoint-increment grids. -/
theorem run_truncated_matrix (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hH : Convex ℝ H) (hcl : IsClosed H)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : IntervalRecords (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    {R : ℕ} (hR : 2≤R) (hd : 0<d)
    (hc : ∀ w s t,s<t → ∀ l k l' k',J.pick (mΩ:=mΩ) s w=some (l,k) → J.pick (mΩ:=mΩ) t w=some (l',k') → 2*k'≤l)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,J.pick (mΩ:=mΩ) s w=some (l,k) → τ w≤s)
    (cap : ℕ) (hcap : ∀ w,((J.grids (mΩ:=mΩ) R hR).live (mΩ:=mΩ) w).card≤cap)
    (L : ℝ) (hL : 0≤L) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective (p.proxObjective zero_le_one hH hcl) hη
    let v := lagVector X n
    let y := lagResidual G P X n
    (∀ s N,0<N → ∀ᵐ w ∂P,N∈(J.grids R hR).grid s w → P[fun u ↦ (rowRadius o X n N u)^2 | G s] w≤L*N) →
    P[fun w ↦ ∑ N∈J.children R w,|⟪truncate R (v (N*R^2) w),truncate R (y N w)⟫| | hτ.measurableSpace]
      ≤ᵐ[P] fun _ ↦ sqrt ((2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*((162+1000*(81+13*L))*(cap:ℝ))) := by
  intro _ G X o v y hrad
  let A := J.grids R hR
  have hinit s w N (hh : N∈A.grid s w) : τ w≤s := by
    obtain ⟨l,k,hp,_⟩ := (J.mem_atDate R s N w).mp hh
    exact hstart s w l k hp
  have hpairs := run_original_pairs run p hη hH hcl rec hrec hU hr hind A τ hτ hinit
    (fun w ↦ J.live_separation hR w (hc w)) cap hcap L hL hrad
  exact run_truncated_matrix_with_pairs run p hη hH hcl rec hrec J hR hd hc τ hτ hstart cap hcap L hL hrad hpairs
end LastIterate.Refinement
