module
public import LastIterate.Refinement.FourthMoment
public import LastIterate.Tracking.DissStopped
/-! Apply the conditional fourth-moment proof to the exact normalized
lag martingale m_N, including when the integer lag is fixed at a stopping
time. The auxiliary-record and bounded-path conventions are unchanged. -/
public section
namespace LastIterate.Refinement
open MeasureTheory ProbabilityTheory Set Filter Real Finset
open scoped BigOperators RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z}
  {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ} {n : ℕ}
  {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

section
variable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
local notation "K" => recordFiltration run.filtration rec hrec
local notation "X" => scaledPath η W

@[expose] noncomputable def lagIncrement (N t : ℕ) : Ω → Euc d :=
  runningWeight N (t-(n-N)) • innovation K P X t

include hη
theorem lagIncrement_facts (N : ℕ) {t : ℕ} (ht : t<n) :
    Measurable[K (t+1)] (lagIncrement run rec hrec N t) ∧
    (∀ᵐ w ∂P,‖lagIncrement run rec hrec N t w‖≤2) ∧ P[lagIncrement run rec hrec N t | K t]=ᵐ[P] 0 := by
  let c := runningWeight N (t-(n-N))
  have hc0 : 0≤c := by dsimp [c,runningWeight]; positivity
  have hc1 : c≤1 := min_le_left .. 
  have hm : Measurable[K (t+1)] (innovation K P X t) := by
    have hU : Measurable[K (t+1)] (P[motionStep X t | K t]) := stronglyMeasurable_condExp.measurable.mono ((K).mono (Nat.le_succ _)) le_rfl
    exact hU.sub (((scaledPath_adapted run rec hrec ht.le).mono ((K).mono (Nat.le_succ _)) le_rfl).sub (scaledPath_adapted run rec hrec ht))
  have he := innovation_centered (G:=K) X (fun _ hi ↦ scaledPath_memLp run hη hi) ht
  refine ⟨hm.const_smul c,?_,(condExp_smul (μ:=P) c (innovation K P X t) (K t)).trans ?_⟩
  · filter_upwards [scaled_noise_bound run hη ⟨t,ht⟩ K] with w hw
    change ‖c • innovation K P X t w‖≤2
    rw [norm_smul,Real.norm_of_nonneg hc0]
    exact (mul_le_mul hc1 hw (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · filter_upwards [he] with w hw; simp [hw]

omit hη [IsProbabilityMeasure P] in
theorem noiseMean_eq_sum (N : ℕ) (w : Ω) : noiseMean K P X n N w =
    (sqrt N)⁻¹ • blockSum (lagIncrement run rec hrec N) (n-N) N w := by
  simp [noiseMean,blockSum,lagIncrement]

theorem noise_norm4_measurable {N : ℕ} (hN : N≤n) : Measurable (fun w ↦ ‖noiseMean K P X n N w‖^4) := by
  let g := lagIncrement run rec hrec N
  have h1 := (blockSum_adapted («K»:=K) g (n:=n) (a:=n-N) (k:=N) (by omega) (fun t ht ↦ (lagIncrement_facts run hη rec hrec N ht).1)).mono ((K).le _) le_rfl
  simp_rw [noiseMean_eq_sum]
  exact (h1.const_smul (sqrt N)⁻¹).norm.pow_const (4:ℕ)

theorem noise_norm4_cap {N : ℕ} (hN : N≤n) : ∀ᵐ w ∂P,‖noiseMean K P X n N w‖^4 ≤ (2*n:ℝ)^4 := by
  by_cases h : N=0
  · subst N; simp [noiseMean,show (0:ℝ)≤(2*n:ℝ)^4 by positivity]
  have hroot : 1≤sqrt (N:ℝ) := one_le_sqrt.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h))
  have hinv : (sqrt (N:ℝ))⁻¹≤1 := inv_le_one_of_one_le₀ hroot
  filter_upwards [blockSum_bound (lagIncrement run rec hrec N) (a:=n-N) (k:=N) (n:=n) (by omega)
    (fun t ht ↦ (lagIncrement_facts run hη rec hrec N ht).2.1)] with w hw
  rw [noiseMean_eq_sum,norm_smul,norm_inv,Real.norm_of_nonneg (sqrt_nonneg _)]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 1*(2*(N:ℝ)) := mul_le_mul hinv hw (norm_nonneg _) zero_le_one
    _ ≤ 2*(n:ℝ) := by rw [one_mul]; gcongr

theorem noise_fourth_at {s N : ℕ} (hp : 0<N) (hs : s+N≤n) :
    P[fun u ↦ ‖noiseMean K P X n N u‖^4 | K s] ≤ᵐ[P] fun _ ↦ 80 := by
  let g := lagIncrement run rec hrec N
  let S := blockSum g (n-N) N
  have h₄ := block_fourth (a:=n-N) (k:=N) (s:=s) (by omega) (n:=n) (by omega) g
    (fun _ ht ↦ (lagIncrement_facts run hη rec hrec N ht).1)
    (fun _ ht ↦ (lagIncrement_facts run hη rec hrec N ht).2.1)
    (fun _ ht ↦ (lagIncrement_facts run hη rec hrec N ht).2.2)
  let c : ℝ := ((N:ℝ)^2)⁻¹
  have hroot : (sqrt (N:ℝ))^4=(N:ℝ)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (Nat.cast_nonneg _)]
  have heq : (fun u ↦ ‖noiseMean K P X n N u‖^4) = c • (fun u ↦ ‖S u‖^4) := by
    ext u; simp [S,g,noiseMean_eq_sum,norm_smul,c,mul_pow,hroot,Real.norm_of_nonneg (sqrt_nonneg _)]
  rw [heq]
  filter_upwards [h₄,condExp_smul (μ:=P) c (fun u ↦ ‖S u‖^4) (K s)] with w hw he
  rw [he,Pi.smul_apply,smul_eq_mul]
  have hpos : 0<(N:ℝ) := Nat.cast_pos.mpr hp
  exact (mul_le_mul_of_nonneg_left hw.2 (show 0≤c by dsimp [c]; positivity)).trans_eq (by dsimp [c]; field_simp)

theorem noise_fourth_at_stop (τ N : Ω → ℕ) (hτ : IsStoppingTime K (fun w ↦ (τ w:WithTop ℕ)))
    (hNm : Measurable[hτ.measurableSpace] N) (hN : ∀ w,0<N w ∧ τ w+N w≤n) :
    P[fun w ↦ ‖noiseMean K P X n (N w) w‖^4 | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ 80 := by
  let f (k : ℕ) (w : Ω) := ‖noiseMean K P X n k w‖^4
  have hle (w) : N w≤n := by have := hN w; omega
  have hsel := measurable_selected_lag (hNm.mono hτ.measurableSpace_le le_rfl) f (·≤n) hle
    (fun k hk ↦ noise_norm4_measurable run hη rec hrec hk)
  have hfinite : ∀ᵐ w ∂P,∀ k≤n,f k w ≤ (2*n:ℝ)^4 := ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun hk ↦ noise_norm4_cap run hη rec hrec hk
  have hi k (hk : k≤n) : Integrable (f k) P :=
    (integrable_const ((2*n:ℝ)^4)).mono' (noise_norm4_measurable run hη rec hrec hk).aestronglyMeasurable
      (hfinite.mono fun w hw ↦ by simpa [f,Real.norm_of_nonneg (by positivity : 0≤‖noiseMean K P X n k w‖^4)] using hw k hk)
  have hsi : Integrable (fun w ↦ f (N w) w) P := (integrable_const ((2*n:ℝ)^4)).mono' hsel.aestronglyMeasurable
    (hfinite.mono fun w hw ↦ by simpa [f,Real.norm_of_nonneg (by positivity : 0≤‖noiseMean K P X n (N w) w‖^4)] using hw (N w) (hle w))
  have hx := condExp_selected_window K hτ hNm (fun _ k ↦ f k) (fun s k ↦ 0<k ∧ s+k≤n) hN
    (fun _ _ h ↦ hi _ (by omega)) hsi
  have hfix : ∀ᵐ w ∂P, ∀ s k,0<k → s+k≤n → P[f k | K s] w≤80 :=
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun hk ↦ ae_all_iff.mpr fun hs ↦ noise_fourth_at run hη rec hrec hk hs
  filter_upwards [hx,hfix] with w he hw
  exact he.le.trans (hw _ _ (hN w).1 (hN w).2)
end
end LastIterate.Refinement
