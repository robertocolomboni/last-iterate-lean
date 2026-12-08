module
public import LastIterate.OraclePanel.Motion
/-! The forecast comparisons of the oracle: sum their genuine errors
and stop on a predictable ball about the actual population forecast. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped RealInnerProductSpace BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ} {η : ℝ}

theorem telescope_compare (A E V : ℕ → ℝ) (c η : ℝ) (j : ℕ)
    (hs : ∀ i<j,2*η*(A i-c)≤V i-V (i+1)+η^2+2*η*E i) :
    2*η*((∑ i∈Finset.range j,A i)-j*c)≤V 0-V j+j*η^2+2*η*(∑ i∈Finset.range j,E i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ := ih fun i hi ↦ hs i (by omega)
    have h₂ := hs j (by omega)
    simp only [Finset.sum_range_succ,Nat.cast_succ];linarith only [h₁,h₂]

theorem forecast_window (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (hW : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (hD : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    {s₀ s j : ℕ} (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n) {K A u : ℝ} (hK : 0<K) (hA : 0<A) (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[ℱ s₀] I)
    (hmotion : CondSmall P (ℱ s₀) (I∩{ω | K*η*sqrt (j*u)≤panelMotion o η W s j ω}) (exp (-u)))
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ i<j,Measurable[ℱ (s+i+1)] (ξ i))
    (hc : ∀ i<j,P[ξ i|ℱ (s+i)]=ᵐ[P] 0)
    (hbound : ∀ i<j,∀ᵐ ω ∂P, |ξ i ω|≤A*‖(W (s+i) ω:RowVector d)-o.feasibleOrbit hη j (W s ω)‖)
    (hstep : ∀ᵐ ω ∂P,∀ i<j,let q := o.feasibleOrbit hη j (W s ω)
      2*η*(F (W (s+i) ω)-F q) ≤ ‖(W (s+i) ω:RowVector d)-q‖^2-‖(W (s+i+1) ω:RowVector d)-q‖^2+
        η^2+2*η*ξ i ω) :
    ∃ B : Set Ω,MeasurableSet[ℱ n] B ∧ CondSmall P (ℱ s₀) B (2*exp (-u)) ∧
      ∀ᵐ ω ∂P,ω∈I → ω∉B → ∑ l∈Finset.range j,F (W (s+l) ω)≤
        j*(F (o.feasibleOrbit hη j (W s ω))+(5*K^2+8*A*K+1)*η*u) := by
  let R := K*η*sqrt (j*u)
  have hpos : 0<u := by linarith
  have hR : 0<R := by dsimp [R];positivity
  let q (ω : Ω) := o.feasibleOrbit hη j (W s ω)
  have hq : Measurable[ℱ s] q := (o.feasibleOrbit_measurable hη j).comp (hW _ (by omega))
  let D (l : ℕ) := {ω | ‖(W (s+l) ω:RowVector d)-q ω‖≤4*R}
  have hd l (hl:l<j) : MeasurableSet[ℱ (s+l)] (D l) := by
    let : MeasurableSpace Ω := ℱ (s+l)
    exact measurableSet_le (((measurable_subtype_coe.comp (hW _ (by omega))).sub
      (measurable_subtype_coe.comp (hq.mono (ℱ.mono (Nat.le_add_right _ _)) le_rfl))).norm) measurable_const
  have hi l (hl:l<j) : Integrable (ξ l) P := Integrable.of_bound ((hmeas _ hl).mono (ℱ.le _) le_rfl).aestronglyMeasurable
    (A*2) ((hbound _ hl).mono fun w hw ↦ hw.trans (mul_le_mul_of_nonneg_left (hD _ _) hA.le))
  let B := {ω | (4*A*R)*sqrt (2*j*u)≤∑ l∈Finset.range j,(D l).indicator (ξ l) ω}
  obtain ⟨hBm,hBc⟩ := stopped_scalar ℱ hs hj hn ξ D hmeas hi hc hd (by positivity : 0<4*A*R) hpos
    (fun l hl ↦ (hbound l hl).mono fun ω hh hmem ↦ hh.trans (by
      have h := mul_le_mul_of_nonneg_left (show ‖(W (s+l) ω:RowVector d)-q ω‖≤4*R from hmem) hA.le
      linarith only [h]))
  let M := I∩{ω | R≤panelMotion o η W s j ω}
  have hM : MeasurableSet[ℱ n] M := (ℱ.mono (by omega : s₀≤n) _ hI).inter
    (measurableSet_le measurable_const ((motion_measurable ℱ W hW o hη hj hn).mono (ℱ.mono hn) le_rfl))
  change CondSmall P (ℱ s₀) B (exp (-u)) at hBc
  change MeasurableSet[ℱ n] B at hBm
  refine ⟨M∪B,hM.union hBm,by rw [two_mul];exact hmotion.union (ℱ.le n _ hM) (ℱ.le n _ hBm) hBc,?_⟩
  filter_upwards [hstep] with ω hstep
  intro hω hout
  have hmo := (not_le.mp (show ¬R≤panelMotion o η W s j ω from fun he ↦ hout (.inl ⟨hω,he⟩))).le
  obtain ⟨hr,hw⟩ := panelMotion_bounds o hη W s hj ω hmo
  have hor := (o.orbit_est hη (W s ω).2 hj).1 j le_rfl
  change ‖(q ω:RowVector d)-W s ω‖≤3*‖_-_‖ at hor
  rw [←o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hj) hη)] at hor
  have hp := hor.trans (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤3))
  have hact l (hl:l∈Finset.range j) : ω∈D l := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (W (s+l) ω:RowVector d) (W s ω) (q ω)
    rw [norm_sub_rev (W s ω:RowVector d) (q ω)] at hh
    change ‖_-_‖≤4*R
    linarith only [hh,hp,hw l (Finset.mem_range.mp hl).le]
  have hcum : (∑ l∈Finset.range j,ξ l ω)≤(4*A*R)*sqrt (2*j*u) :=
    (Finset.sum_congr rfl (fun l hl ↦ (Set.indicator_of_mem (hact l hl) _).symm)).le.trans
      (lt_of_not_ge (fun he ↦ hout (.inr (show ω∈B from he)))).le
  have hscale : (4*A*R)*sqrt (2*j*u) ≤ 8*A*K*η*j*u := by
    calc _ ≤ (4*A*R)*(2*sqrt (j*u)) := by gcongr;exact window_sqrt_two_le j u
         _ = _ := by dsimp [R];linear_combination (8*A*K*η)*sq_sqrt (mul_nonneg (Nat.cast_nonneg j) hpos.le)
  have hr₂ : (3*R)^2 = 9*K^2*η^2*(j*u) := by
    dsimp [R];rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)];ring
  have hd₂ : ‖(W s ω:RowVector d)-q ω‖^2 ≤ (3*R)^2 := by rw [norm_sub_rev];gcongr
  have h := telescope_compare (fun i ↦ F (W (s+i) ω)) (fun i ↦ ξ i ω)
    (fun i ↦ ‖(W (s+i) ω:RowVector d)-q ω‖^2) (F (q ω)) η j (fun i hi ↦ by simpa only [Nat.add_assoc] using hstep i hi)
  simp only [Nat.add_zero] at h
  apply (mul_le_mul_iff_right₀ (show 0<2*η by positivity)).mp
  have hj' : 0≤(j:ℝ) := Nat.cast_nonneg j
  change 2*η*(∑ l∈Finset.range j,F (W (s+l) ω))≤2*η*(j*(F (q ω)+(5*K^2+8*A*K+1)*η*u))
  nlinarith only [h,hd₂,hr₂,sq_nonneg ‖(W (s+j) ω:RowVector d)-q ω‖,
    mul_le_mul_of_nonneg_left (hcum.trans hscale) (show 0≤2*η by positivity),
    mul_nonneg (mul_nonneg (sq_nonneg K) (sq_nonneg η)) (mul_nonneg hj' hpos.le),
    mul_le_mul_of_nonneg_left hu (mul_nonneg hj' (sq_nonneg η))]
end LastIterate.OraclePanel
