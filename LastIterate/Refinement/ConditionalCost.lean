module
public import LastIterate.Refinement.CostIntegrability
/-! Local stochastic cost from actual learner quantities. Only the
conditional moment of the paper's radius remains on the right. -/
public section
namespace LastIterate.Refinement
open Set Real Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem conditional_four_costs {m : MeasurableSpace Ω} (hm : m≤mΩ)
    (T R M A B : Ω → ℝ) (hT : Integrable T P) (hR : Integrable R P) (hM : Integrable M P)
    (hA : Integrable A P) (hB : Integrable B P) (i j k : ℝ)
    (h : ∀ w,T w≤200*(1+i*R w+M w+j*A w+k*B w)) :
    ∀ᵐ w ∂P,P[T | m] w≤200*(1+i*P[R | m] w+P[M | m] w+j*P[A | m] w+k*P[B | m] w) := by
  let O : Ω → ℝ := fun _ ↦ 1
  let F := O+i • R
  let L := F+M
  let Q := L+j • A
  let V := Q+k • B
  have hO : Integrable O P := integrable_const 1
  have hF : Integrable F P := hO.add (hR.smul i)
  have hL : Integrable L P := hF.add hM
  have hQ : Integrable Q P := hL.add (hA.smul j)
  have hV : Integrable V P := hQ.add (hB.smul k)
  have he := condExp_mono (m:=m) hT (hV.smul (200:ℝ)) (Eventually.of_forall h)
  filter_upwards [he,condExp_smul (μ:=P) (200:ℝ) V m,condExp_add hQ (hB.smul k) m,
    condExp_add hL (hA.smul j) m,condExp_add hF hM m,condExp_add hO (hR.smul i) m,
    condExp_smul (μ:=P) i R m,condExp_smul (μ:=P) j A m,condExp_smul (μ:=P) k B m] with w z z₀ z₁ z₂ z₃ z₄ zr za zb
  change P[T | m] w≤P[(200:ℝ) • V | m] w at z
  change P[V | m] w=_ at z₁; change P[Q | m] w=_ at z₂; change P[L | m] w=_ at z₃; change P[F | m] w=_ at z₄
  simp only [z₀,z₁,z₂,z₃,z₄,zr,za,zb,Pi.smul_apply,smul_eq_mul,Pi.add_apply,show P[O | m]=O from condExp_const hm 1] at z
  exact z

theorem normalize_costs {u N R M A B : ℝ} (hN : 0<N) (hu : N/2≤u) (hr : 0≤R)
    (hm : M≤80) (ha : A≤u*4*R) (hb : B≤N*4*R) :
    1+N⁻¹*R+M+(u^2)⁻¹*A+(N^2)⁻¹*B ≤ 81+13*R/N := by
  have hu0 := (half_pos hN).trans_le hu
  have h1 : (u^2)⁻¹*A ≤ 4*R/u := by
    rw [← div_eq_inv_mul,div_le_div_iff₀ (by positivity) hu0]
    nlinarith only [mul_le_mul_of_nonneg_right ha hu0.le]
  have h2 : 4*R/u≤8*R/N := by
    rw [div_le_div_iff₀ hu0 hN]; nlinarith only [mul_le_mul_of_nonneg_right hu hr]
  have h3 : (N^2)⁻¹*B≤4*R/N := by
    rw [← div_eq_inv_mul,div_le_div_iff₀ (by positivity) hN]
    nlinarith only [mul_le_mul_of_nonneg_right hb hN.le]
  rw [← div_eq_inv_mul]; simp only [div_eq_mul_inv,mul_assoc] at h1 h2 h3 ⊢
  linarith only [hm,h1,h2,h3]

variable {Z : Type*} [MeasurableSpace Z] {d n : ℕ} {μ : Measure Z} {H : Set (Euc d)}
  {loss : Euc d → Z → ℝ} {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H}
  {z : ℕ → Ω → Z} {x₀ : H} {K : Set (Euc d)} {f : Euc d → ℝ}
theorem run_local_cost (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (o : ProxObjective K f) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ i,rec i≤mΩ)
    {s N : ℕ} (hp : 0<N) (hs : s+N≤n) :
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let C := upperRowError o G P X n
    let E := lowerRowError G P X n
    let T := terminalCost G P X n N+GridRecords.supportCost X n N C E
    ∀ᵐ w ∂P,P[T | G s] w ≤ 200*(81+13*P[fun v ↦ (rowRadius o X n N v)^2 | G s] w/N) := by
  intro G X C E T
  let u := (N+1)/2
  let R w := (rowRadius o X n N w)^2
  let M w := ‖noiseMean G P X n N w‖^4
  let A w := (upperScalar o G P X n N hp w)^2
  let B w := (lowerScalar G P X n N w)^2
  have hn : N≤n := by omega
  have hma i (hi : i≤n) : Measurable[G i] (X i) := scaledPath_adapted run rec hrec hi
  have hm i (hi : i≤n) : Measurable (X i) := (hma i hi).mono (G.le _) le_rfl
  have hX i (hi : i≤n) : MemLp (X i) 2 P := scaledPath_memLp run hη hi
  have hξ i (hi : i<n) := scaled_noise_bound run hη ⟨i,hi⟩ G
  have sqI {F : Ω → ℝ} (h : MemLp F 2 P) : Integrable (fun w ↦ F w^2) P :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  obtain ⟨hA,hB⟩ := scalar_lag_memLp o X hm hX hξ hp hn
  have hR : Integrable R P := sqI (rowRadius_memLp o X hm hX hp hn)
  have hM : Integrable M P := (integrable_const ((2*n:ℝ)^4)).mono'
    (noise_norm4_measurable run hη rec hrec hn).aestronglyMeasurable ((noise_norm4_cap run hη rec hrec hn).mono
    (fun w hw ↦ by simpa [M,Real.norm_of_nonneg (by positivity : 0≤‖noiseMean G P X n N w‖^4)] using hw))
  have hv := lagVector_memLp X hX hn
  obtain ⟨hC,hE⟩ := row_errors_integrable o X hm hX hξ hp hn
  have hT : Integrable T P := (terminalCost_integrable X hX hn).add
    ((((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).div_const 2).add ((hC.add hE).const_mul 6))
  have hmajor w : T w≤200*(1+(N:ℝ)⁻¹*R w+M w+((u:ℝ)^2)⁻¹*A w+((N:ℝ)^2)⁻¹*B w) := by
    simpa only [T,Pi.add_apply,R,M,A,B,C,E,u,← div_eq_inv_mul] using local_charge_majorant (G:=G) (P:=P) o X w hp hn
  have hcond := conditional_four_costs (G.le s) T R M A B hT hR hM (sqI hA) (sqI hB) _ _ _ hmajor
  obtain ⟨hvarA,hvarB⟩ := both_row_variances o X hma hX hξ hp hs hR
  have hnon : 0≤ᵐ[P] P[R | G s] := condExp_nonneg (.of_forall (fun w ↦ sq_nonneg _))
  filter_upwards [hcond,hvarA,hvarB,noise_fourth_at run hη rec hrec hp hs,hnon] with w hz ha hb hm4 hr
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr hp
  have hu : (N:ℝ)/2≤u := (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show N≤u*2 by dsimp [u]; omega))
  exact hz.trans (mul_le_mul_of_nonneg_left (normalize_costs hN hu hr hm4 ha hb) (by norm_num))
end LastIterate.Refinement
