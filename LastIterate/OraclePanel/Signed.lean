module
public import LastIterate.OraclePanel.Slope
/-! The signed slope error with the actual terminal point. The
predictable part is controlled before reading that point, and the
remaining vector is exposed under the conditional product law. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace
variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {d k n : ℕ}
    {H : Set (RowVector d)} {F : RowVector d → ℝ} {η : ℝ}

theorem signed_window (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (hW : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (hD : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    {s₀ s j : ℕ} (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n) {K u : ℝ} (hK : 0<K) (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[ℱ s₀] I)
    (hmotion : CondSmall P (ℱ s₀) (I∩{ω | K*η*sqrt (j*u)≤panelMotion o η W s j ω}) (exp (-u)))
    (X : ℕ → Ω → Packet d k) (U : Ω → A) (κ : Kernel A (Packet d k)) [IsMarkovKernel κ]
    (hU : Measurable[ℱ s] U) (hX : ∀ i<j,Measurable[ℱ (s+i+1)] (X (s+i)))
    (hκ : ∀ i<j,newLaw P ℱ X (s+i)=ᵐ[P] fun w ↦ κ (U w))
    (g : Ω → RowVector d) (hg : Measurable[ℱ s] g) (m : Ω → Fin k → ℝ)
    (hLaw : ∀ᵐ w ∂P,LawSpec (κ (U w)) (g w) (m w)) (hcap : ∀ l<j,∀ᵐ w ∂P,‖(X (s+l) w).1‖≤1) :
    ∃ B : Set Ω,MeasurableSet[ℱ n] B ∧ CondSmall P (ℱ s₀) B (3*exp (-u)) ∧ ∀ᵐ ω ∂P, ω∈I → ω∉B →
      ‖(W (s+j) ω:RowVector d)-W s ω‖≤K*η*sqrt (j*u) ∧
      -(20*K*η*j*u)≤∑ l∈Finset.range j,⟪(X (s+l) ω).1-g ω,(W (s+l) ω:RowVector d)-W (s+j) ω⟫ := by
  let R := K*η*sqrt (j*u)
  have hpos : 0<u := by linarith
  have hR : 0<R := by dsimp [R]; positivity
  let Y (l:ℕ) (ω:Ω) := slope (g ω) (X (s+l) ω)
  let Δ (l:ℕ) (ω:Ω) := (W (s+l) ω:RowVector d)-W s ω
  let M := I ∩ {ω | R ≤ panelMotion o η W s j ω}
  let D := {ω | (2*R)*sqrt (2*j*u) ≤ ∑ l∈Finset.range j,({w | ‖Δ l w‖≤R}).indicator (fun w ↦ -⟪Y l w,Δ l w⟫) ω}
  let V := {ω | 16*sqrt (j*u) ≤ ‖∑ i:Fin j, Y i.val ω‖}
  have hmM : MeasurableSet[ℱ n] M := (ℱ.mono (by omega : s₀≤n) _ hI).inter
    (measurableSet_le measurable_const ((motion_measurable ℱ W hW o hη hj hn).mono (ℱ.mono hn) le_rfl))
  have hmc : CondSmall P (ℱ s₀) M (exp (-u)) := hmotion
  have hmΔ l (hl:l<j) : Measurable[ℱ (s+l)] (Δ l) :=
    (measurable_subtype_coe.comp (hW _ (by omega))).sub
      (measurable_subtype_coe.comp ((hW s (by omega)).mono (ℱ.mono (Nat.le_add_right _ _)) le_rfl))
  obtain ⟨hdm,hdc⟩ := predictable_slope ℱ X U κ hs hj hn hX hκ g hg m hLaw Δ hmΔ (fun _ _ _ ↦ hD _ _) hR hpos
  change MeasurableSet[ℱ n] D at hdm
  change CondSmall P (ℱ s₀) D (exp (-u)) at hdc
  obtain ⟨hvm',hv⟩ := vector_window ℱ X U κ hj hU hX hκ g hg m hLaw hu
  have hvm : MeasurableSet[ℱ n] V := ℱ.mono hn _ hvm'
  have hvc : CondSmall P (ℱ s₀) V (exp (-u)) := hv.tower (ℱ.mono hs) (ℱ.le s)
  have hMD := hmc.union (ℱ.le _ _ hmM) (ℱ.le _ _ hdm) hdc
  have hMDV := hMD.union (ℱ.le _ _ (hmM.union hdm)) (ℱ.le _ _ hvm) hvc
  refine ⟨(M∪D)∪V,(hmM.union hdm).union hvm,by convert hMDV using 1; ring,?_⟩
  have heq : ∀ᵐ ω ∂P,∀ i:Fin j,Y i.val ω=(X (s+i.val) ω).1-g ω := by
    filter_upwards [hLaw,ae_all_iff.mpr (fun i : Fin j ↦ hcap i.val i.isLt)] with ω hl hh i
    exact ite_eq_left ((norm_sub_le ..).trans (by linarith only [hh i,hl.norm_mean]))
  filter_upwards [heq] with ω heq
  intro hi hω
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
  have hrw : (∑ l∈I, ⟪(X (s+l) ω).1-g ω,(W (s+l) ω:RowVector d)-W (s+j) ω⟫)=
      ∑ l∈I, ⟪Y l ω,(W (s+l) ω:RowVector d)-W (s+j) ω⟫ :=
    Finset.sum_congr rfl (fun l hl ↦ congrArg (fun v ↦ ⟪v,(W (s+l) ω:RowVector d)-W (s+j) ω⟫)
      (heq ⟨l,Finset.mem_range.mp hl⟩).symm)
  rw [hrw]
  change -(20*K*η*j*u) ≤ ∑ l∈I, ⟪Y l ω,(W (s+l) ω:RowVector d)-W (s+j) ω⟫
  simp only [he,inner_sub_right,Finset.sum_sub_distrib,← sum_inner]
  rw [Finset.sum_neg_distrib] at hsum
  change -(20*K*η*j*u) ≤ (∑ l∈I,⟪Y l ω,Δ l ω⟫)-⟪y,Δ j ω⟫
  linarith only [hsum.trans hsc,hpair]
end LastIterate.OraclePanel
