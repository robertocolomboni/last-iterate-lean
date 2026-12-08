module

public import LastIterate.Panel.LocalComparison
public import LastIterate.Panel.LocalExposure

/-! # Predictable and terminal pieces of the panel-slope error -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped RealInnerProductSpace BigOperators

variable {Ω Z A : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace A] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ} {n : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- A lower bound on the slope error paired with the *terminal* iterate,
not a martingale argument treating that iterate as predictable. -/
theorem masked_slope_window (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s₀ s j : ℕ} (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n) {K u : ℝ} (hK : 0<K) (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[run.filtration s₀] I) (hmotion : CondSmall P (run.filtration s₀)
      (I ∩ {ω | K*η*sqrt (j*u) ≤ panelMotion o η W s j ω}) (exp (-u)))
    (U : Ω → A) (hU : Measurable[run.filtration s] U) (h : A → Z → RowVector d)
    (hm : Measurable (Function.uncurry h)) (hh : ∀ a y, ‖h a y‖ ≤ 1) :
    ∃ B : Set Ω, MeasurableSet[run.filtration n] B ∧ CondSmall P (run.filtration s₀) B (3*exp (-u)) ∧
      ∀ ω∈I, ω∉B → ‖(W (s+j) ω:RowVector d)-W s ω‖ ≤ K*η*sqrt (j*u) ∧
        -(20*K*η*j*u) ≤ ∑ l∈Finset.range j, ⟪h (U ω) (z (s+l) ω)-∫y,h (U ω) y ∂μ,(W (s+l) ω:RowVector d)-W (s+j) ω⟫ := by
  let R := K*η*sqrt (j*u)
  have hpos : 0<u := by linarith
  have hR : 0<R := by dsimp [R]; positivity
  let G (a:A) (y:Z) := h a y - ∫z,h a z ∂μ
  have hG : Measurable (Function.uncurry G) := hm.sub (hm.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
  have hbG (a y) : ‖G a y‖ ≤ 2 := by
    have mg : ‖∫z,h a z ∂μ‖ ≤ 1 := by simpa using norm_integral_le_of_norm_le (μ := μ) (f := h a)
                                            (integrable_const (1:ℝ)) (.of_forall (hh a))
    exact (norm_sub_le ..).trans (by linarith only [hh a y,mg])
  have hcG (a) : (∫z,G a z ∂μ)=0 := by
    have hi : Integrable (h a) μ := Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable 1 (.of_forall (hh a))
    simp [G,integral_sub hi (integrable_const _)]
  let Y (l:ℕ) (ω:Ω) := G (U ω) (z (s+l) ω)
  let Δ (l:ℕ) (ω:Ω) := (W (s+l) ω:RowVector d)-W s ω
  let M := I ∩ {ω | R ≤ panelMotion o η W s j ω}
  let D := {ω | (2*R)*sqrt (2*j*u) ≤ ∑ l∈Finset.range j,({w | ‖Δ l w‖≤R}).indicator (fun w ↦ -⟪Y l w,Δ l w⟫) ω}
  let V := {ω | 16*sqrt (j*u) ≤ ‖∑ i:Fin j, Y i.val ω‖}
  have hmM : MeasurableSet[run.filtration n] M := (run.filtration.mono (by omega : s₀≤n) _ hI).inter
    (measurableSet_le measurable_const ((panelMotion_measurable run o hη hj hn).mono (run.filtration.mono hn) le_rfl))
  have hmc : CondSmall P (run.filtration s₀) M (exp (-u)) := hmotion
  obtain ⟨hdm,hdc⟩ := stopped_slope_tail run hs hj hn U hU h hm hh hR hpos
  change MeasurableSet[run.filtration n] D at hdm
  change CondSmall P (run.filtration s₀) D (exp (-u)) at hdc
  have hY (i : Fin j) : Measurable[run.filtration n] (Y i.val) := by
    let l : Fin n := ⟨s+i.val,by omega⟩
    exact hG.comp ((hU.mono (run.filtration.mono (by omega)) le_rfl).prodMk
      ((run.sample_measurable_succ l).mono (run.filtration.mono (by dsimp [l]; omega)) le_rfl))
  have hvm : MeasurableSet[run.filtration n] V := by
    let : MeasurableSpace Ω := run.filtration n
    exact measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun i _ ↦ hY i)).norm
  obtain ⟨hSm,hSi,hSl⟩ := run.fresh_block hn
  have hv : CondSmall P (run.filtration s) V (exp (-u)) := condExp_vector_sum_tail
    (run.filtration.le s) hj hG hbG hcG hU hSm hSi hSl hu
  have hvc := hv.tower (run.filtration.mono hs) (run.filtration.le s)
  have hMD := hmc.union (run.filtration.le _ _ hmM) (run.filtration.le _ _ hdm) hdc
  have hMDV := hMD.union (run.filtration.le _ _ (hmM.union hdm)) (run.filtration.le _ _ hvm) hvc
  refine ⟨(M∪D)∪V,(hmM.union hdm).union hvm,by convert hMDV using 1; ring,?_⟩
  intro ω hi hω
  have hM := (not_le.mp (show ¬ R≤panelMotion o η W s j ω from fun he ↦ hω (.inl (.inl ⟨hi,he⟩)))).le
  obtain ⟨_,hw⟩ := panelMotion_bounds o hη W s hj ω hM
  have hdist := hw j le_rfl
  refine ⟨hdist,?_⟩
  let I := Finset.range j
  have hD : (∑ l∈I, ({w | ‖Δ l w‖≤R}).indicator (fun w ↦ -⟪Y l w,Δ l w⟫) ω) ≤ (2*R)*sqrt (2*j*u) :=
    (lt_of_not_ge (fun he ↦ hω (.inl (.inr (show ω∈D from he))))).le
  have hact (l) (hl:l∈I) : ω∈{w | ‖Δ l w‖≤R} := hw l (Finset.mem_range.mp hl).le
  have hsum : (∑ l∈I, -⟪Y l ω,Δ l ω⟫) ≤ (2*R)*sqrt (2*j*u) :=
    (Finset.sum_congr rfl (fun l hl ↦ (Set.indicator_of_mem (hact l hl) _).symm)).le.trans hD
  have hsc : (2*R)*sqrt (2*j*u) ≤ 4*K*η*j*u := by
    calc _ ≤ (2*R)*(2*sqrt (j*u)) := by gcongr; exact window_sqrt_two_le j u
         _ = _ := by dsimp [R]; linear_combination (4*K*η)*sq_sqrt (mul_nonneg (Nat.cast_nonneg j) hpos.le)
  have hnorm : ‖∑ i:Fin j, Y i.val ω‖ ≤ 16*sqrt (j*u) :=
    (lt_of_not_ge (fun he ↦ hω (.inr (show ω∈V from he)))).le
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Y i ω)] at hnorm
  let y := ∑ l∈I,Y l ω
  have hpair : ⟪y,Δ j ω⟫ ≤ 16*K*η*j*u :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ((mul_le_mul hnorm hdist
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp [R]; linear_combination (16*K*η)*sq_sqrt (mul_nonneg (Nat.cast_nonneg j) hpos.le))))
  have he (l) : (W (s+l) ω:RowVector d)-W (s+j) ω = Δ l ω-Δ j ω := by dsimp [Δ]; abel
  change -(20*K*η*j*u) ≤ ∑ l∈I, ⟪Y l ω,(W (s+l) ω:RowVector d)-W (s+j) ω⟫
  simp only [he,inner_sub_right,Finset.sum_sub_distrib,← sum_inner]
  rw [Finset.sum_neg_distrib] at hsum
  change -(20*K*η*j*u) ≤ (∑ l∈I,⟪Y l ω,Δ l ω⟫)-⟪y,Δ j ω⟫
  linarith only [hsum.trans hsc,hpair]

/-- The absolute-error version in the manuscript: use the same argument
with the predictable sample slope negated, without reversing the terminal
chord or imposing an independence condition on the final iterate. -/
theorem masked_slope_absolute (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s₀ s j : ℕ} (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n) {K u : ℝ} (hK : 0<K) (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[run.filtration s₀] I) (hmotion : CondSmall P (run.filtration s₀)
      (I ∩ {ω | K*η*sqrt (j*u) ≤ panelMotion o η W s j ω}) (exp (-u)))
    (U : Ω → A) (hU : Measurable[run.filtration s] U) (h : A → Z → RowVector d)
    (hm : Measurable (Function.uncurry h)) (hh : ∀ a y, ‖h a y‖ ≤ 1) :
    ∃ B : Set Ω, MeasurableSet[run.filtration n] B ∧ CondSmall P (run.filtration s₀) B (6*exp (-u)) ∧
      ∀ ω∈I, ω∉B → ‖(W (s+j) ω:RowVector d)-W s ω‖ ≤ K*η*sqrt (j*u) ∧
        |∑ l∈Finset.range j, ⟪h (U ω) (z (s+l) ω)-∫y,h (U ω) y ∂μ,(W (s+l) ω:RowVector d)-W (s+j) ω⟫| ≤ 20*K*η*j*u := by
  obtain ⟨B,hmB,hB,hgood⟩ := masked_slope_window run o hη hs hj hn hK hu I hI hmotion U hU h hm hh
  obtain ⟨B',hmB',hB',hgood'⟩ := masked_slope_window run o hη hs hj hn hK hu I hI hmotion U hU
    (fun a y ↦ -h a y) hm.neg (fun a y ↦ by simpa using hh a y)
  have hsmall := hB.union (run.filtration.le n _ hmB) (run.filtration.le n _ hmB') hB'
  refine ⟨B∪B',hmB.union hmB',by convert hsmall using 1; ring,?_⟩
  intro ω hi hω
  obtain ⟨hd,hl⟩ := hgood ω hi (fun he ↦ hω (.inl he))
  have h' := (hgood' ω hi (fun he ↦ hω (.inr he))).2
  have he (x y:RowVector d) : -x - -y = -(x-y) := by abel
  simp only [integral_neg,he,inner_neg_left,Finset.sum_neg_distrib,neg_le_neg_iff] at h'
  exact ⟨hd,abs_le.mpr ⟨hl,h'⟩⟩

end LastIterate.Panel
