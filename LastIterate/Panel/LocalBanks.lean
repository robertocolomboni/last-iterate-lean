module

public import LastIterate.Panel.LocalCertified
public import LastIterate.Panel.LocalSelection
public import LastIterate.Panel.LocalDensity

/-! # Paid fixed averages and randomly selected slope-error windows -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped BigOperators RealInnerProductSpace
variable {Ω Z A : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [MeasurableSpace A]
    {d r : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

@[expose] noncomputable def MotionOn (P : Measure Ω) (m : MeasurableSpace Ω) (I : Set Ω)
    (o : ProxObjective H (populationRisk μ loss)) (W : ℕ → Ω → H)
    (n J : ℕ) (η K u : ℝ) : Prop :=
  ∀ j, 0<j → j≤J → @CondSmall Ω mΩ P m (I∩{ω | K*η*sqrt (j*u) ≤ panelMotion o η W (n-j) j ω}) (exp (-u))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem end_field_le (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) :
    run.filtration n ≤ seed.field ⊔ ⨆ i:Fin n,mZ.comap (z i.val) :=
  sup_le le_sup_left (iSup_le fun i ↦ iSup_le fun _ ↦ (le_iSup (fun l:Fin n ↦ mZ.comap (z l.val)) i).trans le_sup_right)

/-- Simultaneous means of the fixed windows of lengths twice the
prescribed bases. These estimates do not depend on the sampled lags. -/
theorem mean_window_family (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s J : ℕ} (hs : s+J≤n) {K u : ℝ} (hK : 0<K) (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[run.filtration s] I)
    (hm : MotionOn P (run.filtration s) I o W n J η K u)
    (a : Fin r → ℕ) (ha : ∀ b,0<a b ∧ a b≤J) :
    ∃ B : Set Ω, MeasurableSet[run.filtration n] B ∧
      CondSmall P (run.filtration s) B (r*(2*exp (-u))) ∧ ∀ᵐ ω ∂P, ω∈I → ω∉B → ∀ b,
        ∑ l∈Finset.Icc 1 (a b),populationRisk μ loss (W (n-l) ω) ≤
          a b*(populationRisk μ loss (o.feasibleOrbit hη (a b) (W (n-a b) ω)) + (5*K^2+24*K+1)*η*u) := by
  classical
  have hf b := masked_comparison_window run p o hη (by have := ha b; omega : s≤n-a b)
    (ha b).1 (by have := ha b; omega : n-a b+a b≤n) hK hu I hI (hm _ (ha b).1 (ha b).2)
  choose B hB hC hg using hf
  let D := ⋃ b∈(Finset.univ : Finset (Fin r)),B b
  refine ⟨D,Finset.univ.measurableSet_biUnion (fun i _ ↦ hB i),?_,?_⟩
  · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      CondSmall.finUnion Finset.univ B (fun _ ↦ 2*exp (-u))
        (fun i _ ↦ run.filtration.le _ _ (hB i)) (fun i _ ↦ hC i)
  · filter_upwards [ae_all_iff.mpr hg] with ω hω
    intro hi hd b
    rw [reverse_suffix_sum (fun l ↦ populationRisk μ loss (W l ω)) (by have := ha b; omega)]
    exact (hω b hi (fun he ↦ hd (by simp only [D,Set.mem_iUnion,Finset.mem_univ,exists_prop]; exact ⟨b,trivial,he⟩))).2

/-- The actual row, one draw per lag interval, receives just one
two-sided error budget per coordinate even when the allowable integer
interval is very long. -/
theorem slope_window_family (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s J : ℕ} (hs : s+J≤n)
    {K u : ℝ} (hK : 0<K) (hu : 2≤u) (I : Set Ω) (hI : MeasurableSet[run.filtration s] I)
    (hm : MotionOn P (run.filtration s) I o W n J η K u)
    (U : Ω → A) (hU : Measurable[run.filtration (n-J)] U) (h : A → Z → RowVector d)
    (hmh : Measurable (Function.uncurry h)) (hh : ∀ a y, ‖h a y‖≤1)
    (T : Fin r → Finset ℕ) (ht : ∀ b,∀ j∈T b,0<j ∧ j≤J)
    (a : Ω → Fin r → ℕ) (ha : Measurable a)
    (hind : Indep (run.filtration n) (MeasurableSpace.comap a inferInstance) P)
    (hav : ∀ᵐ ω ∂P,∀ b,a ω b∈T b) :
    ∃ B : Set Ω, MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P (run.filtration s) B (r*(6*exp (-u))) ∧ ∀ᵐ ω ∂P, ω∈I → ω∉B → ∀ b,
        ‖(W n ω:RowVector d)-W (n-a ω b) ω‖ ≤ K*η*sqrt (a ω b*u) ∧
        |∑ l∈Finset.range (a ω b), ⟪h (U ω) (z (n-a ω b+l) ω)-∫y,h (U ω) y ∂μ,(W (n-a ω b+l) ω:RowVector d)-W n ω⟫| ≤ 20*K*η*a ω b*u := by
  let good (j:ℕ) (ω:Ω) := ω∈I → ‖(W n ω:RowVector d)-W (n-j) ω‖ ≤ K*η*sqrt (j*u) ∧
    |∑ l∈Finset.range j, ⟪h (U ω) (z (n-j+l) ω)-∫y,h (U ω) y ∂μ,(W (n-j+l) ω:RowVector d)-W n ω⟫| ≤ 20*K*η*j*u
  have hf (b) (j) (hj:j∈T b) : ∃ D : Set Ω, MeasurableSet[run.filtration n] D ∧
      CondSmall P (run.filtration s) D (6*exp (-u)) ∧ ∀ ω∉D,good j ω := by
    obtain ⟨hj₀,hjJ⟩ := ht b j hj
    have hterm : n-j+j=n := by omega
    obtain ⟨D,hd,hc,hg⟩ := masked_slope_absolute run o hη (by omega : s≤n-j) hj₀ hterm.le hK hu I hI
      (hm j hj₀ hjJ) U (hU.mono (run.filtration.mono (by omega)) le_rfl) h hmh hh
    exact ⟨D,hd,hc,fun ω hω hi ↦ by simpa only [good,hterm] using hg ω hi hω⟩
  obtain ⟨B,hB,hC,hg⟩ := choose_lag_exceptions (run.filtration.mono (by omega : s≤n)) (run.filtration.le n)
    T ha hind good (by positivity) hf
  refine ⟨B,hB,hC,?_⟩
  filter_upwards [hav] with ω hω
  intro hi hout b
  exact hg ω hout b (hω b) hi

end LastIterate.Panel
