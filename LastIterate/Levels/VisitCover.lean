module

public import LastIterate.Levels.CountingEvents
public import LastIterate.Levels.OuterData

/-! A true steep visit selects a charged random entry, unless its outermost
deterministic envelope entry is already large. The latter is excluded
globally or by the literal rounded terminal cutoff. -/

public section
namespace LastIterate
open Set Real MeasureTheory

@[expose] noncomputable def steepBin (z : ℝ) (b : ℕ) : ℝ := z/1248*2^b

theorem exists_steep_bin {z x : ℝ} (hz : 0<z) (hx : z/1248≤x) :
    ∃ b, steepBin z b≤x ∧ x<2*steepBin z b := by
  have hbase : 0<z/1248 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (x/(z/1248))
  have hh : ∃ i, x<steepBin z i := by
    refine ⟨k,?_⟩
    have hp : (k:ℝ)<(2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self : k<2^k)
    exact (div_lt_iff₀' hbase).mp (hk.trans hp)
  classical
  let k := Nat.find hh
  have hk' := Nat.find_spec hh
  change x<steepBin z k at hk'
  have hk₀ : 0<k := by
    by_contra! h
    simp [show k=0 by omega,steepBin] at hk'
    linarith
  refine ⟨k-1,le_of_not_gt (Nat.find_min hh (show k-1<k by omega)),?_⟩
  rw [show 2*steepBin z (k-1)=steepBin z k by
    calc
      _ = steepBin z ((k-1)+1) := by simp only [steepBin,pow_succ];ring
      _ = _ := by rw [Nat.sub_add_cancel hk₀]]
  exact hk'

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def steepBinEvent (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n : ℕ) (level z : ℝ) (a b : ℕ) : Set Ω :=
  ⋃ j ∈ chargeGroups n a, steepChargeSet o hη W n j a level z (steepBin z b) ∩
    {w | steepBin z b≤scaleRandomEntry o hη W n j a w}

omit [IsProbabilityMeasure P] in
theorem FiniteSampleRun.steep_visit_cover (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) {level z : ℝ} (hz : 8≤z) (eligible : ℕ → Prop)
    (hdet : ∀ N j m, 16≤N → eligible N → N≤j → j<2*N → steepLag j m≤n →
      n<steepLag j (m+1) → scaleDetEntry η n m<z/624) :
    {w | ∃ s<n, eligible (n-s) ∧ forecastValue o hη W n s w∈Icc level (level+2) ∧
      z≤midpointSlope o hη (n-s) (W s w)} ⊆ ⋃ b, ⋃ a, steepBinEvent o hη W n level z a b := by
  rintro w ⟨s,hs,hel,hv,hσ⟩
  let N := n-s
  have hes : n-N=s := by dsimp [N];omega
  have hNn : N≤n := Nat.sub_le .. 
  have hzt := hσ.trans ((run.midpointSlope_data p o hη N hs.le).2.2 w)
  have hN : 16≤N := by
    have hr : 8≤sqrt (N:ℝ) := hz.trans hzt
    have hN' : (16:ℝ)≤N := by
      nlinarith only [sq_sqrt (Nat.cast_nonneg N),pow_le_pow_left₀ (by norm_num) hr 2]
    exact_mod_cast hN'
  obtain ⟨j,hj,hNj,hjN,hjn⟩ := exists_visit_group (by omega : 0<N) hNn
  obtain ⟨m,hm,hlast⟩ := exists_steep_last (by omega : 0<j) hjn
  let U := scaleEnvelope o hη W n j m w
  have hU : 0≤U := scaleEnvelope_nonneg o hη W n j m w
  rw [← hes] at hv
  have hσ' : z≤midpointSlope o hη N (W (n-N) w) := by simpa only [hes] using hσ
  have hposs := fun {a : ℕ} (ha : a≤m) {u : ℝ} (hu : U≤2*u) ↦
    steep_visit_possible_at_scale o hη W hN hNj hjN hm hlast ha hdiam w
      (by linarith only [hz] : 0≤z) hσ' hv hu
  have hzU : z≤624*U := (hposs (Nat.zero_le _) (by linarith only [hU] : U≤2*U)).1
  obtain ⟨b,hb,hb'⟩ := exists_steep_bin (by linarith only [hz] : 0<z) (by linarith only [hzU,hU] : z/1248≤U)
  obtain ⟨a,ha,hea⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := m))
    (fun i ↦ scaleRandomEntry o hη W n j i w)
  have ham : a≤m := by simpa using ha
  have hdet' := hdet N j m hN hel hNj hjN hm hlast
  have heU : U=scaleRandomEntry o hη W n j a w := by
    have h : scaleDetEntry η n m<U := by linarith only [hdet',hzU]
    dsimp only [U,scaleEnvelope] at h ⊢
    rw [hea] at h ⊢
    exact max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le
  refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨?_,?_,?_⟩⟩⟩⟩
  · exact Finset.mem_filter.mpr ⟨hj,by omega,((steepLag_mono j) ham).trans hm⟩
  · exact (hposs ham hb'.le).2
  · exact hb.trans_eq heU

theorem scaleDetEntry_global {η z : ℝ} {n m : ℕ} (hη : 0<η)
    (hz : 1000000*(1+2/(η*sqrt n))≤z) : scaleDetEntry η n m<z/624 := by
  have hA : 0≤2/(η*sqrt n) := by positivity
  have hh := div_le_self (mul_nonneg (show 0≤(16:ℝ) by norm_num) hA)
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := m))
  change 16*(2/(η*sqrt n))/2^m<z/624
  linarith only [hz,hh,hA]

theorem scaleDetEntry_local {η : ℝ} {n N j m : ℕ} (hη : 0<η) (hN : 16≤N)
    (hel : N≤outerCutoff n (2/(η*sqrt n))) (hNj : N≤j) (hjN : j<2*N)
    (hlast : n<steepLag j (m+1)) : scaleDetEntry η n m≤64 := by
  let A := 2/(η*sqrt n)
  have hA : 0≤A := by dsimp [A];positivity
  have hD : 0<(1+A)^8 := by positivity
  change N≤max 1 ⌊(n:ℝ)/(1+A)^8⌋₊ at hel
  have hfl : N≤⌊(n:ℝ)/(1+A)^8⌋₊ := by omega
  have hrat := (le_div_iff₀ hD).mp ((Nat.cast_le.mpr hfl).trans (Nat.floor_le (by positivity)))
  have h1 : (j:ℝ)<2*N := by exact_mod_cast hjN
  have h2 : (n:ℝ)<(256:ℝ)^(m+1)*j := by exact_mod_cast hlast
  have h3 : (1+A)^8 ≤ 2*256^(m+1) := by
    apply le_of_mul_le_mul_right (a := (j:ℝ)) _ (Nat.cast_pos.mpr (by omega))
    nlinarith only [hrat,h2,mul_le_mul_of_nonneg_right h1.le hD.le]
  have hx : 2*(256:ℝ)^(m+1)≤(4*2^m)^8 := by
    rw [pow_succ,mul_pow,← pow_mul,pow_mul' (2:ℝ) m 8]
    norm_num
    linarith only [show 0≤(256:ℝ)^m by positivity]
  have h4 : 1+A≤4*2^m := le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) (by positivity) (h3.trans hx)
  change 16*A/2^m≤64
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h4]

end LastIterate
