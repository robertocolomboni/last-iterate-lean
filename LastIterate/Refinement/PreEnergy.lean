module
public import LastIterate.Refinement.RunEnergyInputs
public import LastIterate.Refinement.EnergyIntegrability
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter ProbabilityTheory
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def preBound (d R B cap : ℕ) (K L : ℝ) : ℝ :=
  8*log (2*(R:ℝ))*sqrt (max 1 L)*B+
  (discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2)*cap+(162+800*(81+13*K))*cap+
  2*R*sqrt ((2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*((162+1000*(81+13*K))*cap))

theorem pre_energy_with_pairs (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss)) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : IntervalRecords (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,J.pick (mΩ:=mΩ) s w=some (l,k) → τ w≤s) {R : ℕ} (hR : 2≤R) (hd : 0<d)
    (hc : ∀ w s t,s<t → ∀ l k l' k',J.pick (mΩ:=mΩ) s w=some (l,k) → J.pick (mΩ:=mΩ) t w=some (l',k') → 2*k'≤l)
    (B cap : ℕ) (hB : ∀ w,(J.dates (mΩ:=mΩ) w).card≤B) (hcap : ∀ w,((J.grids (mΩ:=mΩ) R hR).live (mΩ:=mΩ) w).card≤cap)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective o₀ hη
    (∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,J.pick s w=some (l,k) →
      P[fun u ↦ (rowRadius o X n j u)^2 | G s] w≤K*j ∧ P[fun u ↦ (rowRadius o X n j u)^4/(j:ℝ)^2 | G s] w≤L) →
    (P[fun w ↦ rowPairs ((J.grids R hR).live w)
      (fun M N ↦ |⟪lagVector X n M w,lagResidual G P X n N w⟫|) | hτ.measurableSpace]
      ≤ᵐ[P] fun _ ↦ 200*(81+13*K)*(cap:ℝ)) →
    P[J.energy (fun j w ↦ envelopeAt o (X n w) j) | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ preBound d R B cap K L := by
  intro _ G X o hmom hpairs
  let S := J.grids R hR
  let top := J.derived IntervalRecords.topPayload IntervalRecords.top_in_interval
  let v := lagVector X n
  let y := lagResidual G P X n
  let C := upperRowError o G P X n
  let E := lowerRowError G P X n
  let F := J.energy (fun j w ↦ envelopeAt o (X n w) j)
  let A w := ∑ k∈top.live w,entrance o X n R k w
  let T w := ∑ N∈J.children R w,badLoss o G P X n R N w
  let Q w := ∑ N∈S.live w,(‖y N w‖^2+C N w+E N w)
  let M w := ∑ N∈J.children R w,|⟪truncate R (v (N*R^2) w),truncate R (y N w)⟫|
  let m := hτ.measurableSpace
  let := mΩ
  have hrad j (hj : 0<j) (hn : j≤n) := radius_fourth_integrable run p hη o₀ hj hn
  have h4 s l k j (hj : 0<j) (hjk : j≤k) := (hmom s l k j hj hjk).mono (fun _ h hw ↦ (h hw).2)
  have h2 s N (hp : 0<N) : ∀ᵐ w ∂P,N∈S.grid s w → P[fun u ↦ (rowRadius o X n N u)^2 | G s] w≤K*N := by
    have hf (l k : ℕ) : ∀ᵐ w ∂P,N≤k → J.pick s w=some (l,k) → P[fun u ↦ (rowRadius o X n N u)^2 | G s] w≤K*N := by
      by_cases h : N≤k
      · exact (hmom s l k N hp h).mono fun _ hh _ e ↦ (hh e).1
      · exact .of_forall fun _ hh ↦ (h hh).elim
    filter_upwards [ae_all_iff.mpr fun l ↦ ae_all_iff.mpr (hf l)] with w hw
    intro hS; obtain ⟨l,k,he,hg⟩ := (J.mem_atDate R s N w).mp hS
    obtain ⟨hl,hlk,_⟩ := J.valid _ _ _ _ he
    exact hw l k (integerGrid_bounds hl hlk hR hg).2 he
  have hinit s w N (hh : N∈S.grid s w) : τ w≤s := by
    obtain ⟨l,k,hp,_⟩ := (J.mem_atDate R s N w).mp hh; exact hstart _ _ _ _ hp
  have hLip := scaled_population_lip p hη
  have hx w : X n w∈scaleDomain η H := by simp [X,scaledPath,scaleDomain,smul_smul,hη.ne']
  have hm i (hi : i≤n) : Measurable (X i) := (scaledPath_adapted run rec hrec hi).mono (G.le i) le_rfl
  have hX i (hi : i≤n) : MemLp (X i) 2 P := scaledPath_memLp run hη hi
  have hξ i (hi : i<n) := scaled_noise_bound run hη ⟨i,hi⟩ G
  have hA := stopped_entry o hLip X (hm n le_rfl) hx J τ hτ hstart hR B hB L hrad h4
  have hT := stopped_discard run hη o hLip rec hrec hx J τ hτ hstart hR cap hcap L hL hrad h4
  have hQ := stopped_response run hη o rec hrec S τ hτ hinit cap hcap K hK h2
  have hM := run_truncated_matrix_with_pairs run p hη o₀.convex.1 o₀.closed rec hrec J hR hd hc τ hτ hstart cap hcap K hK h2 hpairs
  have hiF : Integrable F P := J.energy_integrable _ (fun l k hl hlk _ ↦
    (envelopeDiff_memLp o hLip (hm n le_rfl) hx (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hlk)).integrable (by norm_num))
  have hrR : (2:ℝ)≤R := by exact_mod_cast hR
  have hRpos : 0<(R:ℝ) := by linarith
  have hiA : Integrable A P := by
    apply top.live_integrable; intro k hh
    have hk : 0<(k:ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hh).1
    have hden : 1≤8*(R:ℝ)^2 := by nlinarith [sq_nonneg ((R:ℝ)-2)]
    exact (envelopeDiff_memLp o hLip (hm n le_rfl) hx (div_pos hk (by positivity)) (div_le_self hk.le hden)).integrable (by norm_num)
  have hiT : Integrable T P := by
    dsimp only [T]; simp_rw [←J.child_live hR]
    apply GridRecords.live_integrable; intro N hh
    have hp : 0<N := (Finset.mem_Icc.mp hh).1
    by_cases hm' : N*R^2≤n
    · have h₁ : 0<(N:ℝ)/8 := by positivity
      have hNM := Nat.le_mul_of_pos_right N (pow_pos (by omega : 0<R) 2)
      have h₂ : (N:ℝ)/8≤((N*R^2:ℕ):ℝ)/8 := by gcongr
      simp only [badLoss,ite_eq_left hm']
      exact ((envelopeDiff_memLp o hLip (hm n le_rfl) hx h₁ h₂).integrable (by norm_num)).indicator
        (badPair_measurable (run_row_measurable run hη rec hrec hm').1 (run_row_measurable run hη rec hrec (Finset.mem_Icc.mp hh).2).2.2 R)
    · simp [badLoss,hm']
  have hiQ : Integrable Q P := by
    apply S.live_integrable; intro N hh
    obtain ⟨hp,hn⟩ := Finset.mem_Icc.mp hh
    have hy : MemLp (y N) 2 P := (noiseMean_memLp X hX hn).sub (lagVector_memLp X hX hn)
    obtain ⟨hiC,hiE⟩ := row_errors_integrable o X hm hX hξ hp hn
    exact (((memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp hy).add hiC).add hiE
  have hiM : Integrable M P := J.matrix_integrable hR v y (fun _ hh ↦ (run_row_measurable run hη rec hrec hh).1)
    (fun _ hh ↦ (run_row_measurable run hη rec hrec hh).2.2) hc
  have hdom : F≤ᵐ[P] A+T+Q+(2*(R:ℝ)) • M := by
    filter_upwards [run_adjacent_rows run p hη o₀ rec hrec hU hr hind hR] with w hw
    exact energy_path_bound J o X hR w (hc w) C E (fun _ hp ↦ row_errors_nonneg o X w hp) hw
  have hb := condExp_mono (m:=m) hiF (((hiA.add hiT).add hiQ).add (hiM.smul (2*(R:ℝ)))) hdom
  filter_upwards [hb,condExp_add ((hiA.add hiT).add hiQ) (hiM.smul (2*(R:ℝ))) m,condExp_add (hiA.add hiT) hiQ m,
    condExp_add hiA hiT m,condExp_smul (μ:=P) (2*(R:ℝ)) M m,hA,hT,hQ,hM] with w h e1 e2 e3 e4 ha ht hq hm'
  change P[A | m] w≤_ at ha; change P[T | m] w≤_ at ht
  change P[Q | m] w≤_ at hq; change P[M | m] w≤_ at hm'
  rw [e1,Pi.add_apply,e2,Pi.add_apply,e3,Pi.add_apply,e4,Pi.smul_apply,smul_eq_mul] at h
  exact h.trans (add_le_add (add_le_add (add_le_add ha ht) hq) (mul_le_mul_of_nonneg_left hm' (by positivity)))

/-- The original pre-tuning result, whose pair budget is proved from its
own actual grid. The multiple-selection variant below supplies instead
the budget from the whole opened union, including zero-energy intervals. -/
theorem pre_energy (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss)) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : IntervalRecords (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,J.pick (mΩ:=mΩ) s w=some (l,k) → τ w≤s) {R : ℕ} (hR : 2≤R) (hd : 0<d)
    (hc : ∀ w s t,s<t → ∀ l k l' k',J.pick (mΩ:=mΩ) s w=some (l,k) → J.pick (mΩ:=mΩ) t w=some (l',k') → 2*k'≤l)
    (B cap : ℕ) (hB : ∀ w,(J.dates (mΩ:=mΩ) w).card≤B) (hcap : ∀ w,((J.grids (mΩ:=mΩ) R hR).live (mΩ:=mΩ) w).card≤cap)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective o₀ hη
    (∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,J.pick s w=some (l,k) →
      P[fun u ↦ (rowRadius o X n j u)^2 | G s] w≤K*j ∧ P[fun u ↦ (rowRadius o X n j u)^4/(j:ℝ)^2 | G s] w≤L) →
    P[J.energy (fun j w ↦ envelopeAt o (X n w) j) | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ preBound d R B cap K L := by
  intro _ G X o hmom
  let S := J.grids R hR
  have h2 s N (hp : 0<N) : ∀ᵐ w ∂P,N∈S.grid s w → P[fun u ↦ (rowRadius o X n N u)^2 | G s] w≤K*N := by
    have hf (l k : ℕ) : ∀ᵐ w ∂P,N≤k → J.pick s w=some (l,k) → P[fun u ↦ (rowRadius o X n N u)^2 | G s] w≤K*N := by
      by_cases h : N≤k
      · exact (hmom s l k N hp h).mono fun _ hh _ e ↦ (hh e).1
      · exact .of_forall fun _ hh ↦ (h hh).elim
    filter_upwards [ae_all_iff.mpr fun l ↦ ae_all_iff.mpr (hf l)] with w hw
    intro hS; obtain ⟨l,k,he,hg⟩ := (J.mem_atDate R s N w).mp hS
    obtain ⟨hl,hlk,_⟩ := J.valid _ _ _ _ he
    exact hw l k (integerGrid_bounds hl hlk hR hg).2 he
  have hinit s w N (hh : N∈S.grid s w) : τ w≤s := by
    obtain ⟨l,k,hp,_⟩ := (J.mem_atDate R s N w).mp hh
    exact hstart _ _ _ _ hp
  have hpairs := run_original_pairs run p hη o₀.convex.1 o₀.closed rec hrec hU hr hind
    S τ hτ hinit (fun w ↦ J.live_separation hR w (hc w)) cap hcap K hK h2
  exact pre_energy_with_pairs run p hη o₀ rec hrec hU hr hind J τ hτ hstart hR hd hc B cap hB hcap K L hK hL hmom hpairs
end LastIterate.Refinement
