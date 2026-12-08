module
public import LastIterate.Exact.HarmonicConditional
/-! Telescope the actual conditional inequalities backwards in remaining time,
then test the true initial envelope at an original population minimizer. -/
@[expose] public section
namespace LastIterate.Exact
open Set Finset MeasureTheory ProbabilityTheory Refinement
open scoped BigOperators
noncomputable section
variable {E Ω Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {H : Set E} {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : E → Z → ℝ} {G η D : ℝ} {n : ℕ} {x₀ : H} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}
    {seed : InitialInformation Ω}
variable (P : EnvelopeData H μ loss G) (hη : 0<η) (hc : Convex ℝ H)
    (run : FiniteSampleRun Q μ H loss η G n x₀ seed W z)
    (hex : ∀ᵐ ω ∂Q,∀ i<n,IsExactProx H (fun v ↦ loss v (z i ω)) η (W i ω:E) (W (i+1) ω:E))

def oddSum (n : ℕ) : ℝ := ∑ k∈range n,1/(2*(k:ℝ)+1)

include run hex in
theorem EnvelopeData.harmonic_telescope :
    (∫ ω,populationRisk μ (P.env hη) (W n ω) ∂Q)≤P.psi hη hc n x₀+η*G^2/2*oddSum n := by
  let V (k i : ℕ) := ∫ ω,P.psi hη hc k (W i ω) ∂Q
  let c := η*G^2/2
  have step (k i : ℕ) (hi : i<n) : V k (i+1)≤V (k+1) i+c*(1/(2*k+1)) := by
    have he := P.harmonic_conditional hη hc run hex ⟨i,hi⟩ k
    have hh := integral_mono_ae integrable_condExp ((P.psi_integrable hη hc run (k+1) i hi.le).add (integrable_const _)) he
    simp only [Pi.add_apply,integral_condExp (run.filtration.le i),integral_add (P.psi_integrable hη hc run (k+1) i hi.le)
      (integrable_const _),integral_const,probReal_univ,one_smul] at hh
    exact hh.trans_eq (by dsimp only [V,c]; congr 1; rw [div_mul_eq_div_div]; ring)
  have acc (k : ℕ) (hk : k≤n) : V 0 n≤V k (n-k)+c*oddSum k := by
    induction k with
    | zero => simp [oddSum]
    | succ k ih =>
      let i := n-(k+1)
      have hi : i<n := by dsimp [i]; omega
      have hj : n-k=i+1 := by dsimp [i]; omega
      have h := ih (by omega)
      rw [hj] at h
      have s := step k i hi
      change _≤V (k+1) i+_
      rw [oddSum,sum_range_succ]
      change _≤V (k+1) i+c*(oddSum k+_)
      linarith only [s,h]
  have h := acc n le_rfl
  rw [Nat.sub_self] at h
  have h0 : V n 0=P.psi hη hc n x₀ := by
    have he : (fun ω ↦ P.psi hη hc n (W 0 ω))=ᵐ[Q] fun _ ↦ P.psi hη hc n x₀ :=
      run.initial.mono (fun _ h ↦ congrArg (fun x : H ↦ P.psi hη hc n x) h)
    simpa only [integral_const,probReal_univ,one_smul] using integral_congr_ae he
  rw [h0] at h
  simpa only [V,P.psi_zero] using h

theorem EnvelopeData.psi_initial_eq (hn : 0<n) (x : E) :
    P.psi hη hc n x=sInf ((fun u ↦ populationRisk μ (P.env hη) u+‖u-x‖^2/(4*n*η)) '' H) := by
  let t : ℝ := 2*(n:ℝ)*η
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ht : 0<t := by dsimp [t]; positivity
  let o := P.baseObj hη hc
  have he : 4*(n:ℝ)*η=2*t := by dsimp [t]; ring
  change Condat.potential o t x=_
  rw [Condat.potential,dite_eq_left ht,he]
  apply Eq.symm
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨o.prox t ht x,(o.prox_spec ht x).1,by rw [moreau,o.proxDisplacement_eq ht,norm_sub_rev]⟩
  · rintro _ ⟨u,hu,rfl⟩
    dsimp only
    rw [norm_sub_rev u x]
    exact moreau_test o ht x hu

include hc run hex in
theorem EnvelopeData.harmonic_inf (hn : 0<n) :
    (∫ ω,populationRisk μ (P.env hη) (W n ω) ∂Q)≤
    sInf ((fun u ↦ populationRisk μ (P.env hη) u+‖u-(x₀:E)‖^2/(4*n*η)) '' H)+η*G^2/2*oddSum n := by
  rw [← P.psi_initial_eq hη hc hn]
  exact P.harmonic_telescope hη hc run hex

include P hη hc run hex in
theorem prox_harmonic (hn : 0<n) (hatt : ∃u∈H,IsMinOn (populationRisk μ loss) H u)
    (hd : Metric.infDist (x₀:E) (riskMinimizers H μ loss)≤D) :
    (∫ ω,excessRisk H μ loss (W n ω) ∂Q)≤D^2/(4*n*η)+η*G^2/2*(1+oddSum n) := by
  obtain ⟨u,hu,hdu⟩ := P.data.exists_minimizer_dist_le P.bound_nonneg P.closed hatt hd
  have hmin : IsMinOn (populationRisk μ loss) H u := isMinOn_iff.mpr fun v hv ↦ by
    rw [show populationRisk μ loss u=optimalRisk H μ loss from hu.2]; exact sub_nonneg.mp (excessRisk_nonneg hv hatt)
  let M := populationRisk μ (P.env hη)
  have hi : Integrable (fun ω ↦ M (W n ω)) Q := by simpa only [P.psi_zero] using P.psi_integrable hη hc run 0 n le_rfl
  have hR (ω : Ω) := P.risk_transfer hη (W n ω).2 hu.1 hmin
  have hiR : Integrable (fun ω ↦ M (W n ω)-M u+η*G^2/2) Q := (hi.sub (integrable_const _)).add (integrable_const _)
  have hiE : Integrable (fun ω ↦ excessRisk H μ loss (W n ω)) Q := by
    apply hiR.mono' ((P.data.measurable_feasible_excess P.bound_nonneg).comp
      ((run.adapted n le_rfl).mono (run.filtration.le n) le_rfl)).aestronglyMeasurable
    exact .of_forall fun ω ↦ by
      change |excessRisk H μ loss (W n ω)|≤_
      rw [abs_of_nonneg (excessRisk_nonneg (W n ω).2 hatt)]; exact hR ω
  have hB := integral_mono hiE hiR hR
  have hi' : Integrable (fun ω ↦ M (W n ω)-M u) Q := hi.sub (integrable_const _)
  change (∫ ω,excessRisk H μ loss (W n ω) ∂Q)≤∫ ω,M (W n ω)-M u+η*G^2/2 ∂Q at hB
  rw [integral_add hi' (integrable_const _),integral_sub hi (integrable_const _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at hB
  let t : ℝ := 2*(n:ℝ)*η
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ht : 0<t := by dsimp [t]; positivity
  have hFin := P.harmonic_telescope hη hc run hex
  have htest := moreau_test (P.baseObj hη hc) ht (x₀:E) hu.1
  have he : P.psi hη hc n x₀=moreau (P.baseObj hη hc) t ht x₀ := by
    change Condat.potential _ t _=_
    rw [Condat.potential,dite_eq_left ht]
  rw [he] at hFin
  have hD := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdu 2) (by positivity : 0≤2*t)
  rw [show 4*(n:ℝ)*η=2*t by dsimp [t]; ring]
  dsimp only [M] at hB
  linarith only [hB,hFin,htest,hD]
end
end LastIterate.Exact
