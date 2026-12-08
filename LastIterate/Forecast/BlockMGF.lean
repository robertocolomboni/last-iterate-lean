module

public import LastIterate.Forecast.Path

/-! Conditional exponential moments of squared tracking errors. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem condExp_exp_sq_of_tracking_tail (hm : m ≤ mΩ) {U : Ω → ℝ} (hU : Measurable U)
    (h₀ : ∀ w, 0 ≤ U w) {M : ℝ} (hM : ∀ᵐ w ∂P, U w ≤ M)
    (htail : ∀ a : ℝ, 4 ≤ a → P[({w | a ≤ U w}.indicator (fun _ ↦ (1:ℝ))) | m] ≤ᵐ[P]
      fun _ ↦ exp (-(9/512)*a^2)) :
    P[fun w ↦ exp ((U w)^2/256) | m] ≤ᵐ[P] fun _ ↦ exp 2 := by
  let t := fun j : ℕ ↦ 16*sqrt j
  let S := fun j ↦ {w | t j ≤ U w}
  let C := fun j : ℕ ↦ exp ((j:ℝ)+1)
  let Y := fun j ↦ C j • (S j).indicator (fun _ ↦ (1:ℝ))
  have hi (j) : Integrable (Y j) P :=
    ((integrable_const (1:ℝ)).indicator (measurableSet_le measurable_const hU)).smul _
  have hpos (j w) : 0 ≤ Y j w := by by_cases hh : w ∈ S j <;> simp [Y,hh,C,(exp_pos _).le]
  have hts (j) : (t j)^2=256*j := by dsimp [t];rw [mul_pow,sq_sqrt (by positivity)];ring
  have hupper (j) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ t (j+1)) : exp (x^2/256) ≤ C j := by
    have hh := pow_le_pow_left₀ hx h 2
    rw [hts,Nat.cast_succ] at hh
    exact exp_le_exp.mpr (by linarith only [hh])
  have hterm (j) : P[Y j | m] ≤ᵐ[P] fun _ ↦ exp 1*(1/2:ℝ)^j := by
    by_cases hj : j=0
    · subst j
      have hz : S 0=univ := eq_univ_iff_forall.mpr (fun w ↦ by simpa [S,t] using h₀ w)
      have he : Y 0=fun _ ↦ exp 1 := by funext w;simp [Y,C,hz]
      rw [he,condExp_const hm]
      exact Filter.Eventually.of_forall fun _ ↦ by simp
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1≤j by omega)
    have hth : 4 ≤ t j := by dsimp [t];linarith [one_le_sqrt.mpr hj']
    have hsm := condExp_smul (μ := P) (C j) ((S j).indicator (fun _ ↦ (1:ℝ))) m
    filter_upwards [hsm,htail (t j) hth] with w hw hh
    change P[C j • (S j).indicator (fun _ ↦ (1:ℝ)) | m] w ≤ _
    rw [hw]
    refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
    change exp ((j:ℝ)+1)*exp (-(9/512)*(t j)^2) ≤ _
    rw [hts,← exp_add]
    calc exp ((j:ℝ)+1+-(9/512)*(256*j)) ≤ exp (1+(j:ℝ)*(-1)) :=
           exp_le_exp.mpr (by linarith only [hj'])
         _ ≤ _ := by
           rw [exp_add, exp_nat_mul]
           apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
           apply pow_le_pow_left₀ (exp_pos _).le
           rw [exp_neg,one_div]
           exact (inv_le_inv₀ (exp_pos (1:ℝ)) (by norm_num : (0:ℝ)<2)).mpr
             (by linarith [add_one_le_exp (1:ℝ)])
  obtain ⟨N,hN⟩ := exists_nat_ge ((max M 1)^2)
  have hcap : M ≤ t (N+1) := by
    have hh := sqrt_le_sqrt (show (max M 1)^2 ≤ ((N+1:ℕ):ℝ) by push_cast;linarith)
    rw [sqrt_sq (by positivity)] at hh
    exact (le_max_left _ _).trans (hh.trans (le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num)))
  have hdom (n : ℕ) (w : Ω) (hc : U w ≤ t (n+1)) :
      exp ((U w)^2/256) ≤ ∑ j ∈ Finset.range (n+1), Y j w := by
    induction n with
    | zero =>
      have hz : w ∈ S 0 := by simpa [S,t] using h₀ w
      simpa [Y,hz] using hupper 0 (h₀ w) hc
    | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases h : U w ≤ t (n+1)
      · exact le_add_of_le_of_nonneg (ih h) (hpos _ _)
      · have hmem : w∈S (n+1) := le_of_not_ge h
        have hsum := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (n+1)) ↦ hpos j w)
        simpa [Y,hmem] using (le_add_of_nonneg_of_le hsum (hupper (n+1) (h₀ w) hc))
  let a := Finset.range (N+1)
  have hid : (fun w ↦ exp ((U w)^2/256)) ≤ᵐ[P] ∑ j ∈ a, Y j := by
    filter_upwards [hM] with w hw
    simpa [a,Finset.sum_apply] using hdom N w (hw.trans hcap)
  have hY := integrable_finsetSum' a (fun j _ ↦ hi j)
  have hI : Integrable (fun w ↦ exp ((U w)^2/256)) P := hY.mono'
    (((hU.pow_const (2:ℕ)).div_const 256).exp.aestronglyMeasurable) (by
      filter_upwards [hid] with w hw;simpa [Real.norm_of_nonneg (exp_pos _).le] using hw)
  have hmj := condExp_mono (m := m) hI hY hid
  filter_upwards [hmj,condExp_finsetSum (μ := P) (s := a) (fun j _ ↦ hi j) m,ae_all_iff.mpr hterm]
    with w h₁ h₂ h₃
  rw [h₂,Finset.sum_apply] at h₁
  refine h₁.trans ((Finset.sum_le_sum (fun j (_ : j∈a) ↦ h₃ j)).trans ?_)
  rw [← Finset.mul_sum]
  have hgeo (l : ℕ) : ∑ j ∈ Finset.range l, (1/2:ℝ)^j+2*(1/2:ℝ)^l=2 := by
    induction l with
    | zero => norm_num
    | succ l ih => rw [Finset.sum_range_succ,pow_succ];linarith only [ih]
  calc _ ≤ exp 1*2 := mul_le_mul_of_nonneg_left (by
         dsimp [a]; linarith only [hgeo (N+1),show 0≤(1/2:ℝ)^(N+1) by positivity]) (exp_pos _).le
       _ ≤ exp 1*exp 1 := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (1:ℝ)]) (exp_pos _).le
       _ = exp 2 := by rw [← exp_add];norm_num

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- A chronological block error is revealed at its endpoint and has a
uniform conditional squared exponential moment at its start. -/
theorem FiniteSampleRun.interval_error_data
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η) {u h N : ℕ}
    (hh : 0 < h) (hhN : h ≤ N) (hn : u+h ≤ n) :
    let U := intervalError o hη W u h N
    (∀ w, 0 ≤ U w) ∧ Measurable[run.filtration (u+h)] U ∧ (∀ᵐ w ∂P, U w ≤ 2*n) ∧
      P[fun w ↦ exp ((U w)^2/256) | run.filtration u] ≤ᵐ[P] fun _ ↦ exp 2 := by
  intro U
  let d := η*sqrt N
  have hN := hh.trans_le hhN
  have hroot := one_le_sqrt.mpr (Nat.one_le_cast.mpr hN : 1≤(N:ℝ))
  have hd : 0 < d := mul_pos hη (sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  have h₀ (w) : 0 ≤ U w :=
    div_nonneg ((trackingError_ge_iff o hη W _ _ _ _).mpr ⟨0,Nat.zero_le _,norm_nonneg _⟩) hd.le
  have hW (i) (hi : i ≤ u+h) : Measurable[run.filtration (u+h)] (W i) :=
    (run.adapted i (hi.trans hn)).mono (run.filtration.mono hi) le_rfl
  have hmD : Measurable[run.filtration (u+h)] (trackingError o hη W u h) := by
    let := run.filtration (u+h)
    exact Finset.measurable_range_sup'' (fun i hi ↦
      ((measurable_subtype_coe.comp (hW (u+i) (by omega))).sub (measurable_subtype_coe.comp
        ((o.feasibleOrbit_measurable hη i).comp (hW u (by omega))))).norm)
  have hm : Measurable[run.filtration (u+h)] U := hmD.div_const _
  have hUm := hm.mono (run.filtration.le _) le_rfl
  have hcap : ∀ᵐ w ∂P, U w ≤ 2*n := by
    filter_upwards [run.tracking_error_cap p o hη] with w hw
    apply (div_le_iff₀ hd).mpr
    refine (hw u h hn).trans ?_
    have hdh : η ≤ d := le_mul_of_one_le_right hη.le hroot
    gcongr
    exact_mod_cast (show h ≤ n by omega)
  refine ⟨h₀,hm,hcap,condExp_exp_sq_of_tracking_tail (run.filtration.le _) hUm h₀ hcap ?_⟩
  intro a ha
  let S := {w | a ≤ U w}
  let T := trackingEvent o hη W u h a
  have hs : MeasurableSet S := measurableSet_le measurable_const hUm
  have ht : MeasurableSet T := run.trackingEvent_measurable o hη a hn
  have hst : S ⊆ T := by
    intro w hw
    change a ≤ trackingError o hη W u h w/d at hw
    apply (trackingError_ge_iff o hη W u h w _).mp
    refine le_trans ?_ ((le_div_iff₀ hd).mp hw)
    dsimp [d]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hhN)) (mul_nonneg (by linarith) hη.le)
  have hdom : S.indicator (fun _ ↦ (1:ℝ)) ≤ᵐ[P] T.indicator (fun _ ↦ (1:ℝ)) := by
    apply Filter.Eventually.of_forall
    intro w
    by_cases hw : w∈S
    · simp [hw,hst hw]
    · by_cases ht' : w∈T <;> simp [hw,ht']
  exact (condExp_mono ((integrable_const _).indicator hs) ((integrable_const _).indicator ht) hdom).trans
    (run.tracking_fixed_window p o hη ha hh hn)

end LastIterate
