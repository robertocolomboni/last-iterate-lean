module
public import LastIterate.Refinement.ScaledSupport
import all LastIterate.Averages
/-! Source population rows instantiated jointly on the normalized learner.
The error variables are the explicit random quantities in 3493–3509. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ}
  {G : Filtration ℕ mΩ} {P : Measure Ω} {H : Set (Euc d)} {F : Euc d → ℝ}
@[expose] noncomputable def lagDiameter (X : ℕ → Ω → Euc d) (n N : ℕ) (w : Ω) : ℝ :=
  (range (N+1)).sup' nonempty_range_add_one (fun j ↦ ‖X (n-N+j) w-X (n-N) w‖)
omit mΩ in
theorem lagDiameter_spec (X : ℕ → Ω → Euc d) (n N : ℕ) (w : Ω) {j : ℕ} (hj : j≤N) :
    ‖X (n-N+j) w-X (n-N) w‖≤lagDiameter X n N w :=
  le_sup' (fun j ↦ ‖X (n-N+j) w-X (n-N) w‖) (mem_range.mpr (by omega : j<N+1))

@[expose] noncomputable def upperRowError (o : ProxObjective H F) (G : Filtration ℕ mΩ) (P : Measure Ω)
    (X : ℕ → Ω → Euc d) (n N : ℕ) (w : Ω) : ℝ :=
  let u := (N+1)/2
  if hu : 0<(u:ℝ) then
    let p := o.prox u hu (X (n-N) w)
    ‖X (n-N) w-X n w‖^2/(2*((u:ℝ)-(N:ℝ)/8))+1+
      |∑ j∈range u,⟪innovation G P X (n-N+j) w,X (n-N+j) w-p⟫|/u
  else 0
@[expose] noncomputable def lowerRowError (G : Filtration ℕ mΩ) (P : Measure Ω)
    (X : ℕ → Ω → Euc d) (n N : ℕ) (w : Ω) : ℝ :=
  let D := lagDiameter X n N w
  16*D^2/N + 1/2 +
    (sqrt N*‖lagResidual G P X n N w‖*D +
      |∑ j∈range N,runningWeight N j*⟪innovation G P X (n-N+j) w,X (n-N+j) w-X (n-N) w⟫|+(D^2+N)/2)/rowWeight N

theorem row_errors_nonneg (o : ProxObjective H F) (X : ℕ → Ω → Euc d) (w : Ω) {N : ℕ} (hp : 0<N) :
    0≤upperRowError o G P X n N w ∧ 0≤lowerRowError G P X n N w := by
  have hD : 0≤lagDiameter X n N w := (norm_nonneg _).trans (lagDiameter_spec X n N w (Nat.zero_le N))
  have hω : 0≤rowWeight N := (by positivity : (0:ℝ)≤N/2).trans (row_weight_bounds hp).1
  have hu : 0<(((N+1)/2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : (N:ℝ)/8<(((N+1)/2:ℕ):ℝ) :=
    (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (show N<((N+1)/2)*8 by omega))
  simp only [upperRowError,lowerRowError,dite_eq_left hu]; constructor <;> positivity

theorem path_rows (o : ProxObjective H F) (X : ℕ → Ω → Euc d) (w : Ω)
    (hmem : ∀ j≤n,X j w∈H)
    (hmot : ∀ j<n,‖X j w-X (j+1) w‖≤1)
    (hs : ∀ j<n,∀ z∈H,F (X j w)+⟪P[motionStep X j | G j] w,z-X j w⟫-1/2≤F z)
    {N : ℕ} (hp : 0<N) (hn : N≤n) :
    let h := moreau o ((N:ℝ)/8) (by positivity) (X n w)
    F (GridRecords.meanStart X n N w) ≤ h+upperRowError o G P X n N w ∧
    ∀ z∈H,h+⟪(sqrt N/rowWeight N) • lagResidual G P X n N w,z-X n w⟫-lowerRowError G P X n N w≤F z := by
  intro h
  let U j := X (n-N+j) w
  let B j := P[motionStep X (n-N+j) | G (n-N+j)] w
  have h1 j (hj : j<N) : U j∈H := hmem _ (by omega)
  have h2 j (hj : j<N) : ‖U j-U (j+1)‖≤1 := hmot _ (by omega)
  have h3 j (hj : j<N) := hs (n-N+j) (by omega)
  have hD j (hj : j≤N) : ‖U j-U 0‖≤lagDiameter X n N w := lagDiameter_spec X n N w hj
  have hu : 0<(((N+1)/2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hz j : B j-(U j-U (j+1))=innovation G P X (n-N+j) w := by
    simp [B,U,innovation,motionStep,Nat.add_assoc]
  have hlast : U N=X n w := by simp [U,Nat.sub_add_cancel hn]
  constructor
  · have ht := upper_row o U B hp h1 h2 h3
    dsimp only at ht
    rw [hlast] at ht
    simp only [upperRowError,dite_eq_left hu]
    simpa only [GridRecords.meanStart,iterateAverage,h,hz,U,Nat.add_zero] using ht
  · intro z hzH
    have ht := lower_row o U B hp (ramp_conditional_motion (G:=G) (P:=P) X hp hn w) h1 h2 hD h3 hzH
    dsimp only at ht
    rw [hlast] at ht
    simpa only [h,lowerRowError,hz,U,Nat.add_zero] using ht

variable {Z : Type*} [MeasurableSpace Z] [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
  {loss : Euc d → Z → ℝ} {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H}
  {z : ℕ → Ω → Z} {x₀ : H}
theorem run_population_rows (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hc : Convex ℝ H) (hcl : IsClosed H)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {S : MeasurableSpace Ω} (hS : S≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔S)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) S P) :
    let G := recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec
    let X := scaledPath η W
    let f := scaleRisk η (populationRisk μ loss)
    let o := scaleObjective (p.proxObjective zero_le_one hc hcl) hη
    ∀ᵐ w ∂P,∀ N (hp : 0<N),N≤n →
      let h := moreau o ((N:ℝ)/8) (by positivity) (X n w)
      f (GridRecords.meanStart X n N w) ≤ h+upperRowError (mΩ:=mΩ) o G P X n N w ∧
      ∀ v∈scaleDomain η H,h+⟪(sqrt N/rowWeight N) • lagResidual (mΩ:=mΩ) G P X n N w,v-X n w⟫-lowerRowError (mΩ:=mΩ) G P X n N w≤f v := by
  intro G X f o
  let := mΩ
  filter_upwards [normalized_common_support run p hη rec hrec hS hr hind] with w hw
  intro N hp hn
  apply path_rows o X w _ (fun j hj ↦ (hw ⟨j,hj⟩).1) (fun j hj ↦ (hw ⟨j,hj⟩).2) hp hn
  intro j _
  simp [X,scaledPath,scaleDomain,smul_smul,hη.ne']
end LastIterate.Refinement
