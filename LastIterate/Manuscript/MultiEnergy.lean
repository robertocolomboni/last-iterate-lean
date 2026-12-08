module
public import LastIterate.Manuscript.MultiIntervals

/-! The unoptimized envelope theorem with arbitrary interval count M, and
the pair lemma for the full (possibly same-date) union of grid points. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Classical RealInnerProductSpace

theorem preBound_general {d R B cap : ℕ} (hR : 2≤R) {K L : ℝ} (hK : 0≤K) (hL : 0≤L) :
    preBound d R B cap K L≤energyFactor 1 K L*
      ((B:ℝ)*log (2*(R:ℝ))+cap+(R:ℝ)^2*sqrt ((cap:ℝ)*d*log (1+(cap:ℝ)/d))) := by
  let a := 8*sqrt (max 1 L)
  let b := discardFactor L+(162+800*(81+13*K))
  let c := 2*sqrt (2*(162+1000*(81+13*K)))
  let M := (cap:ℝ)*d*log (1+(cap:ℝ)/d)
  have hR' : (2:ℝ)≤R := by exact_mod_cast hR
  have hr : 0<(R:ℝ) := by linarith
  have hlog : 0≤log (2*(R:ℝ)) := log_nonneg (by linarith)
  have hld : 0≤log (1+(cap:ℝ)/d) := log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg cap (α:=ℝ)) (Nat.cast_nonneg d)])
  have hm : 0≤M := by dsimp [M];positivity
  have hq : 0≤discardFactor L := by dsimp [discardFactor];positivity
  have hz : log (2*(R:ℝ))≤(R:ℝ)^2 := by nlinarith only [log_le_sub_one_of_pos (by positivity : 0<2*(R:ℝ)),sq_nonneg ((R:ℝ)-1)]
  have he : 8*log (2*(R:ℝ))*sqrt (max 1 L)*B = a*((B:ℝ)*log (2*(R:ℝ))) := by dsimp [a];ring
  have hdi : discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2 ≤ discardFactor L :=
    (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hz hq)
  have hd : (discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2)*cap+(162+800*(81+13*K))*cap≤b*cap := by
    exact (add_le_add (mul_le_mul_of_nonneg_right hdi (Nat.cast_nonneg cap))
      (le_refl ((162+800*(81+13*K))*cap))).trans_eq (by dsimp [b];ring)
  let C := 162+1000*(81+13*K)
  have hC : 0≤C := by dsimp [C];positivity
  have heq : (2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*(C*cap)=(2*C)*((R:ℝ)^2*M) := by dsimp [M];ring
  have hmat : 2*R*sqrt ((2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*(C*cap))=c*((R:ℝ)^2*sqrt M) := by
    rw [heq,sqrt_mul (by positivity),sqrt_mul (sq_nonneg _),sqrt_sq hr.le]
    dsimp [c,C];ring
  have ha' : 0≤a := by dsimp [a];positivity
  have hb' : 0≤b := by dsimp [b];positivity
  have hc' : 0≤c := by dsimp [c];positivity
  have hfac : energyFactor 1 K L=a+b+c := by dsimp [energyFactor,a,b,c];ring
  let f := energyFactor 1 K L
  have h₁ : a≤f := by dsimp [f];rw [hfac];linarith
  have h₂ : b≤f := by dsimp [f];rw [hfac];linarith
  have h₃ : c≤f := by dsimp [f];rw [hfac];linarith
  have hmain : preBound d R B cap K L≤a*((B:ℝ)*log (2*(R:ℝ)))+b*cap+c*((R:ℝ)^2*sqrt M) := by
    dsimp only [preBound]
    rw [show 162+1000*(81+13*K)=C from rfl,hmat]
    linarith only [he,hd]
  refine hmain.trans ?_
  change _≤f*(_+_+_)
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))) (mul_le_mul_of_nonneg_right h₃ (by positivity))

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- Unlike the deletion used for the energy, the pair inequality here counts
every singleton and every lag in the actual union, retaining rejected grids. -/
theorem multi_grid_pairs (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hc : Convex ℝ H) (hcl : IsClosed H)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : MultiIntervals (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,(l,k)∈J.picks (mΩ:=mΩ) s w → τ w≤s)
    {R : ℕ} (hR : 2≤R) (cap : ℕ) (hcap : ∀ w,((J.unionGrid (mΩ:=mΩ) R hR).live (mΩ:=mΩ) w).card≤cap)
    (K : ℝ) (hK : 0≤K) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective (p.proxObjective zero_le_one hc hcl) hη
    (∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,(l,k)∈J.picks s w →
      P[fun u ↦ (rowRadius o X n j u)^2 | G s] w≤K*j) →
    let e := fun w ↦ rowPairs ((J.unionGrid R hR).live w)
      (fun M N ↦ |⟪lagVector X n M w,lagResidual (mΩ:=mΩ) G P X n N w⟫|)
    (P[e | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ 200*(81+13*K)*(cap:ℝ)) ∧
      (∫ w,e w ∂P)≤200*(81+13*K)*(cap:ℝ) := by
  intro _ G X o hmom e
  let := mΩ
  have hrad s N (hp : 0<N) : ∀ᵐ w ∂P,N∈(J.unionGrid R hR).grid s w →
      P[fun u ↦ (rowRadius o X n N u)^2 | G s] w≤K*N := by
    have hcell (l k : ℕ) : ∀ᵐ w ∂P,N≤k → (l,k)∈J.picks s w →
        P[fun u ↦ (rowRadius o X n N u)^2 | G s] w≤K*N := by
      by_cases h : N≤k
      · exact (hmom s l k N hp h).mono (fun _ hw _ ↦ hw)
      · exact .of_forall (fun _ h' ↦ (h h').elim)
    filter_upwards [ae_all_iff.mpr fun l ↦ ae_all_iff.mpr (hcell l)] with w hw hN
    obtain ⟨l,k,hp',hgrid⟩ := (J.unionGrid_mem R hR s N w).mp hN
    obtain ⟨hl,hlk,_⟩ := J.valid s w l k hp'
    exact hw l k (integerGrid_bounds hl hlk hR hgrid).2 hp'
  have hb := run_original_pairs run p hη hc hcl rec hrec hU hr hind (J.unionGrid R hR) τ hτ
    (fun s w N h ↦ by obtain ⟨l,k,hp,_⟩ := (J.unionGrid_mem R hR s N w).mp h;exact hstart s w l k hp)
    (J.union_separated hR) cap hcap K hK hrad
  refine ⟨hb,?_⟩
  have h := integral_mono_ae integrable_condExp (integrable_const _) hb
  simpa only [integral_condExp hτ.measurableSpace_le,integral_const,probReal_univ,one_smul] using h

/-- Free-ratio estimate with the actual underlying numerical coefficient.
This stronger version is used both for the displayed unoptimized bound and
for the tuning with the original, sharper dimensional constant. -/
theorem multi_grid_energy_raw (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss))
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : MultiIntervals (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,(l,k)∈J.picks (mΩ:=mΩ) s w → τ w≤s)
    {R : ℕ} (hR : 2≤R) (hd : 0<d) (B cap : ℕ)
    (hB : ∀ w,∑ s∈Finset.range (n+1),(J.picks (mΩ:=mΩ) s w).card≤B)
    (hcap : ∀ w,((J.unionGrid (mΩ:=mΩ) R hR).live (mΩ:=mΩ) w).card≤cap)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective o₀ hη
    let e := J.energy (fun j w ↦ envelopeAt o (X n w) j)
    (∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,(l,k)∈J.picks s w →
      P[fun u ↦ (rowRadius o X n j u)^2 | G s] w≤K*j ∧
      P[fun u ↦ (rowRadius o X n j u)^4/(j:ℝ)^2 | G s] w≤L) →
    let Q := preBound d R B cap K L
    (P[e | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ Q) ∧ (∫ w,e w ∂P)≤Q := by
  intro _ G X o e hmom Q
  let := mΩ
  let J' := J.positiveIntervals
  -- Form and bound the full opened union *before* deleting the
  -- zero-energy endpoint intervals. All pair contributions are nonnegative.
  have hfull := multi_grid_pairs run p hη o₀.convex.1 o₀.closed rec hrec hU hr hind
    J τ hτ hstart hR cap hcap K hK
    (fun s l k j hj hjk ↦ (hmom s l k j hj hjk).mono (fun w hw hp ↦ (hw hp).1))
  let v := lagVector X n
  let y := lagResidual G P X n
  let all := fun w ↦ rowPairs ((J.unionGrid R hR).live w) (fun M N ↦ |⟪v M w,y N w⟫|)
  let kept := fun w ↦ rowPairs ((J'.grids R hR).live w) (fun M N ↦ |⟪v M w,y N w⟫|)
  have hX i (hi : i≤n) : MemLp (X i) 2 P := scaledPath_memLp run hη hi
  have hv N (hh : N≤n) : MemLp (v N) 2 P := lagVector_memLp X hX hh
  have hy N (hh : N≤n) : MemLp (y N) 2 P := (noiseMean_memLp X hX hh).sub (hv _ hh)
  have hi (S : GridRecords G n) : Integrable (fun w ↦ rowPairs (S.live w)
      (fun M N ↦ |⟪v M w,y N w⟫|)) P :=
    S.live_pair_integrable _ (fun N hN M hM ↦
      inner_abs_integrable (hv M (Finset.mem_Icc.mp hM).2) (hy N (Finset.mem_Icc.mp hN).2))
  have hmono : kept≤ᵐ[P] all := .of_forall fun w ↦ rowPairs_mono (J.positive_live_subset hR w)
    (fun _ _ ↦ abs_nonneg _)
  have hpairs : P[kept|hτ.measurableSpace]≤ᵐ[P] fun _ ↦ 200*(81+13*K)*(cap:ℝ) :=
    (condExp_mono (m:=hτ.measurableSpace) (hi (J'.grids R hR)) (hi (J.unionGrid R hR)) hmono).trans hfull.1
  have hpre := pre_energy_with_pairs run p hη o₀ rec hrec hU hr hind J' τ hτ
    (fun s w l k h ↦ hstart s w l k ((J.positive_pick s l k w).mp h).1)
    hR hd (fun w s t hst l k a b hs ht ↦ J.earlier w s t hst l k a b
      ((J.positive_pick s l k w).mp hs).1 ((J.positive_pick t a b w).mp ht).1)
    B cap (fun w ↦ (J.positive_count w).trans (hB w))
    (fun w ↦ (Finset.card_le_card (J.positive_live_subset hR w)).trans (hcap w))
    K L hK hL (fun s l k j hj hjk ↦ (hmom s l k j hj hjk).mono (fun w h hp ↦ h ((J.positive_pick s l k w).mp hp).1))
    hpairs
  have hEq : J'.energy (fun j w ↦ envelopeAt o (X n w) j)=e := funext (J.energy_eq _)
  rw [hEq] at hpre
  refine ⟨hpre,?_⟩
  have h := integral_mono_ae integrable_condExp (integrable_const _) hpre
  simpa only [integral_condExp hτ.measurableSpace_le,integral_const,probReal_univ,one_smul] using h

/-- The unoptimized energy lemma as displayed in the paper. Its
second/fourth moment premises are weaker than the all-p premise. -/
theorem multi_grid_energy (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss))
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : MultiIntervals (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,(l,k)∈J.picks (mΩ:=mΩ) s w → τ w≤s)
    {R : ℕ} (hR : 2≤R) (hd : 0<d) (B cap : ℕ)
    (hB : ∀ w,∑ s∈Finset.range (n+1),(J.picks (mΩ:=mΩ) s w).card≤B)
    (hcap : ∀ w,((J.unionGrid (mΩ:=mΩ) R hR).live (mΩ:=mΩ) w).card≤cap)
    (K L : ℝ) (hK : 0≤K) (hL : 0≤L) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective o₀ hη
    let e := J.energy (fun j w ↦ envelopeAt o (X n w) j)
    (∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,(l,k)∈J.picks s w →
      P[fun u ↦ (rowRadius o X n j u)^2 | G s] w≤K*j ∧
      P[fun u ↦ (rowRadius o X n j u)^4/(j:ℝ)^2 | G s] w≤L) →
    let Q := energyFactor 1 K L*((B:ℝ)*log (2*(R:ℝ))+cap+(R:ℝ)^2*sqrt ((cap:ℝ)*d*log (1+(cap:ℝ)/d)))
    (P[e | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ Q) ∧ (∫ w,e w ∂P)≤Q := by
  intro _ G X o e hmom Q
  have hh := multi_grid_energy_raw run p hη o₀ rec hrec hU hr hind J τ hτ hstart hR hd B cap hB hcap K L hK hL hmom
  have hbound : preBound d R B cap K L≤Q := preBound_general hR hK hL
  exact ⟨hh.1.trans (.of_forall fun _ ↦ hbound),hh.2.trans hbound⟩

/-- Lemma refine:energy in the new manuscript. Tune the generalized grid
lemma with the same R=max(2,ceil d^(1/8)) and count bound, rather than
taking the earlier one-record-per-date theorem as an extra assumption. -/
theorem multi_energy_stopped (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss))
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : MultiIntervals (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,(l,k)∈J.picks (mΩ:=mΩ) s w → τ w≤s)
    (hd : 0<d) (A K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hB : ∀ w,((∑ s∈Finset.range (n+1),(J.picks (mΩ:=mΩ) s w).card:ℕ):ℝ)≤A*d)
    (hspan : ∀ w s l k,(l,k)∈J.picks (mΩ:=mΩ) s w → log ((k:ℝ)/l)≤A*d) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective o₀ hη
    let e := J.energy (fun j w ↦ envelopeAt o (X n w) j)
    (∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,(l,k)∈J.picks s w →
      P[fun u ↦ (rowRadius o X n j u)^2 | G s] w≤K*j ∧
      P[fun u ↦ (rowRadius o X n j u)^4/(j:ℝ)^2 | G s] w≤L) →
    let C := 5000*(max 1 A)^3*energyFactor 1 K L
    (P[e | hτ.measurableSpace]≤ᵐ[P] fun _ ↦ C*((d:ℝ)^2/log (exp 1*d))) ∧
      (∫ w,e w ∂P)≤C*((d:ℝ)^2/log (exp 1*d)) := by
  intro _ G X o e hmom C
  let := mΩ
  let R := gridRatio d
  let a := max 1 A
  have ha1 : 1≤a := le_max_left .. 
  have ha : 0≤a := zero_le_one.trans ha1
  have hA : A*d≤a*d := mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
  let B : ℕ := ⌊a*d⌋₊
  let cap := countCap d R a
  have hR : 2≤R := le_max_left ..
  have hB' w : ∑ s∈Finset.range (n+1),(J.picks s w).card≤B := Nat.le_floor ((hB w).trans hA)
  have hspan' w s l k hh := (hspan w s l k hh).trans hA
  have hcap w : ((J.unionGrid R hR).live w).card≤cap := Nat.le_floor
    (J.union_count hR w ((hB w).trans hA) (mul_nonneg ha (Nat.cast_nonneg d)) (hspan' w))
  have hpre := multi_grid_energy run p hη o₀ rec hrec hU hr hind J τ hτ hstart
    hR hd B cap hB' hcap K L hK hL hmom
  have hBcap : (B:ℝ)≤a*d := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg d))
  have hR' : (2:ℝ)≤R := by exact_mod_cast hR
  have hlog : 0≤log (2*(R:ℝ)) := log_nonneg (by linarith)
  have hmat : 0≤(R:ℝ)^2*sqrt ((cap:ℝ)*d*log (1+(cap:ℝ)/d)) := by positivity
  have hleft : (B:ℝ)*log (2*(R:ℝ))+cap+(R:ℝ)^2*sqrt ((cap:ℝ)*d*log (1+(cap:ℝ)/d))≤
      a*((d:ℝ)*log (2*(R:ℝ))+cap+(R:ℝ)^2*sqrt ((cap:ℝ)*d*log (1+(cap:ℝ)/d))) := by
    nlinarith only [mul_le_mul_of_nonneg_right hBcap hlog,mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg cap : (0:ℝ)≤cap),
      mul_le_mul_of_nonneg_right ha1 hmat]
  have hsize := many_calibration hd (Nat.cast_nonneg cap) (by nlinarith [sq_nonneg (a-1)] : 1≤a^2)
    (countCap_size (d:=d) hR ha1)
  have hf := energy_factor_nonneg (by norm_num : (0:ℝ)≤1) hK hL
  have hfinal : energyFactor 1 K L*((B:ℝ)*log (2*(R:ℝ))+cap+(R:ℝ)^2*sqrt ((cap:ℝ)*d*log (1+(cap:ℝ)/d)))≤
      C*((d:ℝ)^2/log (exp 1*d)) := by
    refine (mul_le_mul_of_nonneg_left (hleft.trans (mul_le_mul_of_nonneg_left hsize ha)) hf).trans_eq ?_
    dsimp only [C,a];ring
  exact ⟨hpre.1.trans (.of_forall fun _ ↦ hfinal),hpre.2.trans hfinal⟩

/-- Tune the stronger pre-ratio estimate without relaxing the earlier
explicit constant. This general multi-selection formulation is the one
used by the actual distinct-date crossing controller in Energy.lean. -/
theorem multi_energy_stopped_tight (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss))
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : MultiIntervals (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,(l,k)∈J.picks (mΩ:=mΩ) s w → τ w≤s)
    (hd : 0<d) (A K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hB : ∀ w,((∑ s∈Finset.range (n+1),(J.picks (mΩ:=mΩ) s w).card:ℕ):ℝ)≤A*d)
    (hspan : ∀ w s l k,(l,k)∈J.picks (mΩ:=mΩ) s w → log ((k:ℝ)/l)≤A*d) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective o₀ hη
    let e := J.energy (fun j w ↦ envelopeAt o (X n w) j)
    (∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,(l,k)∈J.picks s w →
      P[fun u ↦ (rowRadius o X n j u)^2 | G s] w≤K*j ∧
      P[fun u ↦ (rowRadius o X n j u)^4/(j:ℝ)^2 | G s] w≤L) →
    (P[e | hτ.measurableSpace]≤ᵐ[P] fun _ ↦ energyConstant A K L*((d:ℝ)^2/log (exp 1*d))) ∧
      (∫ w,e w ∂P)≤energyConstant A K L*((d:ℝ)^2/log (exp 1*d)) := by
  intro _ G X o e hmom
  let := mΩ
  let R := gridRatio d
  let a := max 1 A
  have ha1 : 1≤a := le_max_left ..
  have ha : 0≤a := zero_le_one.trans ha1
  have hA : A*d≤a*d := mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
  let B : ℕ := ⌊a*d⌋₊
  let cap := countCap d R a
  have hR : 2≤R := le_max_left ..
  have hB' w : ∑ s∈Finset.range (n+1),(J.picks s w).card≤B := Nat.le_floor ((hB w).trans hA)
  have hspan' w s l k hh := (hspan w s l k hh).trans hA
  have hcap w : ((J.unionGrid R hR).live w).card≤cap := Nat.le_floor
    (J.union_count hR w ((hB w).trans hA) (mul_nonneg ha (Nat.cast_nonneg d)) (hspan' w))
  have hpre := multi_grid_energy_raw run p hη o₀ rec hrec hU hr hind J τ hτ hstart
    hR hd B cap hB' hcap K L hK hL hmom
  have hbCap : (B:ℝ)≤a*d := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg d))
  have h1 := preBound_profile hR ha hK hL (d:=d) (cap:=cap) hbCap
  have h2 := many_calibration hd (Nat.cast_nonneg cap) (by nlinarith [sq_nonneg (a-1)] : 1≤a^2)
    (countCap_size (d:=d) hR ha1)
  have hfac := energy_factor_nonneg ha hK hL
  have hle : preBound d R B cap K L≤energyConstant A K L*((d:ℝ)^2/log (exp 1*d)) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hfac).trans_eq ?_)
    dsimp only [energyConstant,a];ring
  exact ⟨hpre.1.trans (.of_forall fun _ ↦ hle),hpre.2.trans hle⟩

end LastIterate.Refinement
