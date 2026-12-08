module
public import LastIterate.Refinement.EnergyPath
public import LastIterate.Refinement.RunMatrix
public import LastIterate.Refinement.GridCharge
import all LastIterate.Averages
/-! The threshold-good support inequality for the actual neighboring pair,
and the pathwise aggregate of entry, rejection, original row-error and
truncated-matrix charges on the true opened intervals. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter ProbabilityTheory
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem run_adjacent_rows (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss)) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P) {R : ℕ} (hR : 2≤R) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective o₀ hη
    let v := lagVector X n
    let y := lagResidual G P X n
    let C := upperRowError o G P X n
    let E := lowerRowError G P X n
    ∀ᵐ w ∂P,∀ N,0<N → N*R^2≤n →
      increment o X n R N w ≤ badLoss o G P X n R N w+(C (N*R^2) w+E N w)+
        2*R*|⟪truncate R (v (N*R^2) w),truncate R (y N w)⟫| := by
  intro _ G X o v y C E
  let f := scaleRisk η (populationRisk μ loss)
  have hrow := run_population_rows run p hη o₀.convex.1 o₀.closed rec hrec hU hr hind
  have hrr : 0<R := by omega
  have hR' : 0<(R:ℝ) := Nat.cast_pos.mpr hrr
  have hmem w j : X j w∈scaleDomain η H := by simp [X,scaledPath,scaleDomain,smul_smul,hη.ne']
  filter_upwards [hrow] with w hw
  intro N hp hm
  let M := N*R^2
  let B := GridRecords.meanStart X n M w
  have hM : 0<M := Nat.mul_pos hp (pow_pos hrr _)
  have hn := (Nat.le_mul_of_pos_right N (pow_pos hrr 2)).trans hm
  have hb : B∈scaleDomain η H := by
    have h := iterateAverage_mem o.convex.1 (show 0<(M+1)/2 by omega) (w:=fun j ↦ X (n-M+j) w)
      (fun j _ ↦ hmem w (n-M+j))
    simpa [B,GridRecords.meanStart,iterateAverage] using h
  have hsqrt : sqrt (M:ℝ)≤R*sqrt N := by
    dsimp [M]; push_cast; rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hR'.le,mul_comm]
  have he : X n w-B=sqrt (M:ℝ) • v M w := by
    dsimp [v,lagVector,B]; rw [smul_smul,mul_inv_cancel₀ (sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne',one_smul]
  have h := adjacent_row f (Nat.cast_pos.mpr hp) (row_weight_bounds hp).1 hsqrt he
    (hw M hM hm).1 ((hw N hp hn).2 _ hb)
  have h₁ : 0<(N:ℝ)/8 := by positivity
  have h₂ : 0<(M:ℝ)/8 := by positivity
  let A := badPair R (v M) (y N)
  have e : badLoss o G P X n R N=A.indicator (increment o X n R N) := ite_eq_left hm
  rw [e]
  obtain ⟨hc,_⟩ := row_errors_nonneg (G:=G) (P:=P) o X w hM
  obtain ⟨_,he⟩ := row_errors_nonneg (G:=G) (P:=P) o X w hp
  by_cases hA : w∈A
  · rw [indicator_of_mem hA]
    apply (le_add_of_nonneg_right (add_nonneg hc he)).trans
    exact le_add_of_nonneg_right (by positivity)
  · rw [indicator_of_notMem hA,zero_add]
    have ha : ¬((R:ℝ)<‖v M w‖ ∨ (R:ℝ)<‖y N w‖) := hA
    obtain ⟨hv,hy⟩ := not_or.mp ha
    change increment o X n R N w≤C M w+E N w+2*(R:ℝ)*|⟪truncate R (v M w),truncate R (y N w)⟫|
    rw [truncate,ite_eq_left (le_of_not_gt hv),truncate,ite_eq_left (le_of_not_gt hy)]
    change envelopeAt o (X n w) ((N:ℝ)/8)-envelopeAt o (X n w) ((M:ℝ)/8)≤_
    simpa only [envelopeAt,dite_eq_left h₁,dite_eq_left h₂] using h

variable {K : Set (Euc d)} {f : Euc d → ℝ} {G : Filtration ℕ mΩ}
omit [IsProbabilityMeasure P] in
theorem energy_path_bound (J : IntervalRecords G n) (o : ProxObjective K f) (X : ℕ → Ω → Euc d) {R : ℕ}
    (hR : 2≤R) (w : Ω) (hc : ∀ s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l)
    (C E : ℕ → Ω → ℝ) (hCE : ∀ N,0<N → 0≤C N w ∧ 0≤E N w)
    (had : ∀ N,0<N → N*R^2≤n → increment o X n R N w≤badLoss o G P X n R N w+(C (N*R^2) w+E N w)+
      2*R*|⟪truncate R (lagVector X n (N*R^2) w),truncate R (lagResidual G P X n N w)⟫|) :
    let S := (J.grids R hR).live w
    let I := J.children R w
    J.energy (fun j v ↦ envelopeAt o (X n v) j) w ≤
      (∑ k∈(J.derived IntervalRecords.topPayload IntervalRecords.top_in_interval).live w,entrance o X n R k w)+
      (∑ N∈I,badLoss o G P X n R N w)+(∑ N∈S,(‖lagResidual G P X n N w‖^2+C N w+E N w))+
      2*R*(∑ N∈I,|⟪truncate R (lagVector X n (N*R^2) w),truncate R (lagResidual G P X n N w)⟫|) := by
  intro S I
  have htop := J.energy_telescope o X hR w hc
  have hid N (hh : N∈S) := ((J.grids R hR).mem_live w N).mp hh
  have hsum := sum_le_sum (s:=I) (fun N hN ↦ had N (hid N (J.child_sub hR w hN)).1.1
    (hid _ (J.exact_neighbors hR w hc hN).2.1).1.2)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at hsum
  have he := J.sum_row_errors hR w hc (fun N ↦ C N w) (fun N ↦ E N w)
    (fun N hh ↦ (hCE N (hid N hh).1.1).1) (fun N hh ↦ (hCE N (hid N hh).1.1).2)
  have hmaj := sum_le_sum (s:=S) (fun N _ ↦ show C N w+E N w≤‖lagResidual G P X n N w‖^2+C N w+E N w by
    linarith only [sq_nonneg ‖lagResidual G P X n N w‖])
  linarith only [htop,hsum,he, hmaj]
end LastIterate.Refinement
