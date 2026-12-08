module

public import LastIterate.Panel.LocalScores
public import LastIterate.Tracking.Window

/-! # Stopped scalar comparisons at actual predictable arguments -/
public section
namespace LastIterate.Panel

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators RealInnerProductSpace

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure μ] in
/-- Azuma for stopped, predictably selected scalar functions of the next
fresh example. The uniform bound is required *only where the predictable
mask is active*, so neither the original loss nor an unlocalized
martingale increment is assumed bounded or integrable. -/
theorem stopped_fresh_tail (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    {s₀ s j : ℕ} (hs : s₀ ≤ s) (hj : 0 < j) (hn : s+j ≤ n)
    (f : ℕ → Ω → Z → ℝ) (D : ℕ → Set Ω)
    (hD : ∀ l<j, MeasurableSet[run.filtration (s+l)] (D l))
    (hf : ∀ l<j, Measurable[(run.filtration (s+l)).prod mZ] (Function.uncurry (f l)))
    (hc : ∀ l<j, ∀ ω∈D l, (∫ y,f l ω y ∂μ) = 0) {b u : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hB : ∀ l<j, ∀ ω∈D l, ∀ y, |f l ω y| ≤ b) :
    let B := {ω | b*sqrt (2*j*u) ≤ ∑ l ∈ Finset.range j, (D l).indicator (fun w ↦ f l w (z (s+l) w)) ω}
    MeasurableSet[run.filtration n] B ∧
      P[B.indicator (fun _ ↦ (1:ℝ)) | run.filtration s₀] ≤ᵐ[P] fun _ ↦ exp (-u) := by
  classical
  intro B
  let X (l : ℕ) := (D l).indicator (fun w ↦ f l w (z (s+l) w))
  have hXm l (hl:l<j) : Measurable[run.filtration (s+l+1)] (X l) := by
    let i : Fin n := ⟨s+l,by omega⟩
    have hid : @Measurable Ω Ω (run.filtration (s+l+1)) (run.filtration (s+l)) id :=
      measurable_iff_comap_le.mpr (by simpa using run.filtration.mono (Nat.le_succ (s+l)))
    exact ((hf l hl).comp (hid.prodMk (run.sample_measurable_succ i))).indicator
      (run.filtration.mono (Nat.le_succ (s+l)) _ (hD l hl))
  have hXb l (hl:l<j) ω : |X l ω| ≤ b := by
    by_cases h : ω∈D l
    · simpa [X,h] using hB l hl ω h (z (s+l) ω)
    · simp [X,h,hb.le]
  have hXc l (hl:l<j) : P[X l | run.filtration (s+l)] =ᵐ[P] 0 := by
    let i : Fin n := ⟨s+l,by omega⟩
    let g := (Prod.fst ⁻¹' D l).indicator (Function.uncurry (f l))
    have hgm : Measurable[(run.filtration (s+l)).prod mZ] g := (hf l hl).indicator (measurable_fst (hD l hl))
    have he : (fun ω ↦ g (ω,z (s+l) ω)) = X l := by
      funext ω; by_cases h : ω∈D l <;> simp [g,X,h]
    have hi : Integrable (X l) P := Integrable.of_bound ((hXm l hl).mono (run.filtration.le _) le_rfl).aestronglyMeasurable b
      (.of_forall (hXb l hl))
    have hh := condExp_fresh_sample (run.filtration.le (s+l)) (run.observed i) (run.fresh_indep i) (run.law i)
      hgm (he ▸ hi)
    rw [he] at hh
    refine hh.trans (.of_forall fun ω ↦ ?_)
    by_cases h : ω∈D l <;> simp [g,h,hc l hl] 
  have h := condExp_azuma_terminal (P := P) (timeWindow run.filtration s)
    (m := run.filtration s₀) (by simpa [timeWindow] using run.filtration.mono hs) X hj hb
    (fun l hl ↦ by change Measurable[run.filtration (s+(l+1))] (X l); rw [← Nat.add_assoc]; exact hXm l hl)
    hXc (fun l hl ↦ .of_forall (hXb l hl))
    (r := b*sqrt (2*j*u)) (by positivity)
  have he : -(b*sqrt (2*j*u))^2/(2*(j:ℝ)*b^2) = -u := by
    rw [mul_pow,sq_sqrt (by positivity)]
    field_simp
  refine ⟨?_,by rwa [he] at h⟩
  have hnX l (hl:l∈Finset.range j) : Measurable[run.filtration n] (X l) :=
    (hXm l (Finset.mem_range.mp hl)).mono (run.filtration.mono (by have := Finset.mem_range.mp hl; omega)) le_rfl
  let : MeasurableSpace Ω := run.filtration n
  exact measurableSet_le measurable_const (Finset.measurable_fun_sum _ hnX)

variable {d : ℕ} {D : Set (Signs.RowVector d)} {f : Signs.RowVector d → Z → ℝ}
    {V : ℕ → Ω → D} {v₀ : D}

/-- Centered local loss comparison against a single past-dependent forecast
`Q`. Stop if either query leaves the declared distance radius of `V s`.
No bound on `|f v z|` is imposed. -/
theorem stopped_comparison_tail (run : FiniteSampleRun P μ D f η 1 n v₀ seed V z)
    (p : PopulationLossOn D μ f 1) {s₀ s j : ℕ} (hs : s₀ ≤ s) (hj : 0<j) (hn : s+j≤n)
    (Q : Ω → D) (hQ : Measurable[run.filtration s] Q) {R u : ℝ} (hR : 0<R) (hu : 0<u) :
    let active l := {ω | ‖(V (s+l) ω:Signs.RowVector d)-V s ω‖ ≤ R ∧ ‖(Q ω:Signs.RowVector d)-V s ω‖ ≤ R}
    let X l ω := -panelLossDiff μ f (V (s+l) ω) (Q ω) (z (s+l) ω)
    let B := {ω | (4*R)*sqrt (2*j*u) ≤ ∑ l ∈ Finset.range j,(active l).indicator (X l) ω}
    MeasurableSet[run.filtration n] B ∧
      P[B.indicator (fun _ ↦ (1:ℝ)) | run.filtration s₀] ≤ᵐ[P] fun _ ↦ exp (-u) := by
  intro active X B
  have hw l (hl:l<j) : Measurable[run.filtration (s+l)] (V (s+l)) := run.adapted _ (by omega)
  have he l : Measurable[run.filtration (s+l)] Q := hQ.mono (run.filtration.mono (Nat.le_add_right _ _)) le_rfl
  have hbase l : Measurable[run.filtration (s+l)] (V s) := (run.adapted s (by omega)).mono
    (run.filtration.mono (Nat.le_add_right _ _)) le_rfl
  have hf : Measurable (fun x : D ↦ populationRisk μ f x) := p.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable
  apply stopped_fresh_tail run hs hj hn (fun l ω y ↦ -panelLossDiff μ f (V (s+l) ω) (Q ω) y) active
  · intro l hl
    let : MeasurableSpace Ω := run.filtration (s+l)
    exact (measurableSet_le (((measurable_subtype_coe.comp (hw l hl)).sub (measurable_subtype_coe.comp (hbase l))).norm) measurable_const).inter
      (measurableSet_le (((measurable_subtype_coe.comp (he l)).sub (measurable_subtype_coe.comp (hbase l))).norm) measurable_const)
  · intro l hl
    exact (((p.joint_measurable.comp (((hw l hl).comp measurable_fst).prodMk measurable_snd)).sub
      (p.joint_measurable.comp (((he l).comp measurable_fst).prodMk measurable_snd))).sub
      (((hf.comp (hw l hl)).sub (hf.comp (he l))).comp measurable_fst)).neg
  · intro l hl ω _; rw [integral_neg,panelLossDiff_integral p,neg_zero]
  · positivity
  · exact hu
  · intro l hl ω hh y
    rw [abs_neg]
    have h := norm_sub_le_norm_sub_add_norm_sub (V (s+l) ω:Signs.RowVector d) (V s ω) (Q ω)
    rw [norm_sub_rev (V s ω:Signs.RowVector d) (Q ω)] at h
    exact (panelLossDiff_abs_le p (V (s+l) ω) (Q ω) y).trans (by linarith only [hh.1,hh.2,h])

/-- The other predictable stopped sum: fresh centered supporting slopes
paired with the displacement from the *start* of the selected lag. The
terminal point is deliberately absent from these martingale increments. -/
theorem stopped_slope_tail {A : Type*} [MeasurableSpace A]
    (run : FiniteSampleRun P μ D f η 1 n v₀ seed V z) {s₀ s j : ℕ}
    (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n) (U : Ω → A) (hU : Measurable[run.filtration s] U)
    (h : A → Z → Signs.RowVector d) (hm : Measurable (Function.uncurry h)) (hh : ∀ a y, ‖h a y‖ ≤ 1)
    {R u : ℝ} (hR : 0<R) (hu : 0<u) :
    let active l := {ω | ‖(V (s+l) ω:Signs.RowVector d)-V s ω‖ ≤ R}
    let X l ω := -⟪h (U ω) (z (s+l) ω) - ∫ y,h (U ω) y ∂μ,(V (s+l) ω:Signs.RowVector d)-V s ω⟫
    let B := {ω | (2*R)*sqrt (2*j*u) ≤ ∑ l ∈ Finset.range j,(active l).indicator (X l) ω}
    MeasurableSet[run.filtration n] B ∧
      P[B.indicator (fun _ ↦ (1:ℝ)) | run.filtration s₀] ≤ᵐ[P] fun _ ↦ exp (-u) := by
  intro active X B
  let g (a:A) := ∫ y,h a y ∂μ
  let Δ (l : ℕ) (ω : Ω) := (V (s+l) ω:Signs.RowVector d) - V s ω
  have hg : Measurable g := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hUs l : Measurable[run.filtration (s+l)] U := hU.mono (run.filtration.mono (Nat.le_add_right _ _)) le_rfl
  have hΔ l (hl : l<j) : Measurable[run.filtration (s+l)] (Δ l) :=
    (measurable_subtype_coe.comp (run.adapted (s+l) (by omega))).sub (measurable_subtype_coe.comp
      ((run.adapted s (by omega)).mono (run.filtration.mono (Nat.le_add_right _ _)) le_rfl))
  apply stopped_fresh_tail run hs hj hn (fun l ω y ↦ -⟪h (U ω) y - g (U ω),Δ l ω⟫) active
  · intro l hl
    let : MeasurableSpace Ω := run.filtration (s+l)
    exact measurableSet_le (hΔ l hl).norm measurable_const
  · intro l hl
    exact (((hm.comp (((hUs l).comp measurable_fst).prodMk measurable_snd)).sub
      ((hg.comp (hUs l)).comp measurable_fst)).inner (𝕜 := ℝ) ((hΔ l hl).comp measurable_fst)).neg
  · intro l hl ω _
    have hHI : Integrable (h (U ω)) μ := Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable 1 (.of_forall (hh _))
    let G (y : Z) := h (U ω) y - g (U ω)
    have hGI : Integrable G μ := hHI.sub (integrable_const _)
    have hz : (∫ y,G y ∂μ) = 0 := by dsimp [G,g]; rw [integral_sub hHI (integrable_const _)]; simp
    change (∫ y, -⟪G y,Δ l ω⟫ ∂μ) = 0
    have heq : (fun y ↦ -⟪G y,Δ l ω⟫) = fun y ↦ -⟪Δ l ω,G y⟫ := funext fun y ↦ congrArg Neg.neg (real_inner_comm _ _)
    rw [heq,integral_neg]
    have he := (innerSL ℝ (Δ l ω)).integral_comp_comm hGI
    rw [hz,map_zero] at he
    exact neg_eq_zero.mpr he
  · positivity
  · exact hu
  · intro l hl ω hω y
    rw [abs_neg]
    have hg' : ‖g (U ω)‖ ≤ 1 := by simpa using norm_integral_le_of_norm_le (μ := μ) (f := h (U ω)) (integrable_const (1:ℝ)) (.of_forall (hh _))
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (by linarith only [hh (U ω) y,hg'])) hω (norm_nonneg _) (by norm_num))

end LastIterate.Panel
