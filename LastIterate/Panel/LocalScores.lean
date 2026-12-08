module

public import LastIterate.Panel.LocalConditionalSigns
public import LastIterate.Panel.FiniteAnchors

/-! # The actual finite sample score with its common offset canceled -/
public section
namespace LastIterate.Panel

open MeasureTheory ProbabilityTheory Set LastIterate.Signs
open scoped RealInnerProductSpace BigOperators

variable {d k : ℕ} {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
variable {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ}

/-- Concatenate the `d` supporting-slope components and the `k` centered
loss differences into an ordinary score in Euclidean dimension `d+k`. -/
@[expose] noncomputable def panelPack (x : RowVector d) (y : Fin k → ℝ) : RowVector (d+k) :=
  WithLp.toLp 2 (Fin.append (fun i ↦ x i) y)

theorem panelPack_inner (x x' : RowVector d) (y y' : Fin k → ℝ) :
    ⟪panelPack x y,panelPack x' y'⟫ = ⟪x,x'⟫ + ∑ i, y i*y' i := by
  simp [panelPack,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_add,mul_comm]

theorem measurable_panelPack {T : Type*} [MeasurableSpace T] {x : T → RowVector d} {y : Fin k → T → ℝ}
    (hx : Measurable x) (hy : ∀ i, Measurable (y i)) : Measurable (fun t ↦ panelPack (x t) (fun i ↦ y i t)) := by
  apply (MeasurableEquiv.toLp 2 (Fin (d+k) → ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa [Fin.append_left,Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hx
  · simpa [Fin.append_right] using hy j

/-- Center the loss *difference* at a fixed anchor, without assuming any
bound on the absolute sample losses. -/
@[expose] noncomputable def panelLossDiff (μ : Measure Z) (loss : RowVector d → Z → ℝ)
    (v w : RowVector d) (z : Z) := (loss v z-loss w z) - (populationRisk μ loss v-populationRisk μ loss w)

theorem panelLossDiff_abs_le (p : PopulationLossOn H μ loss 1) (v w : H) (z : Z) :
    |panelLossDiff μ loss v w z| ≤ 2*‖(v:RowVector d)-w‖ := by
  apply (abs_sub _ _).trans
  have h1 := p.sample_lipschitz _ v.property _ w.property z
  have h2 := p.abs_risk_sub_le v.property w.property
  linarith

theorem panelLossDiff_integral (p : PopulationLossOn H μ loss 1) (v w : H) :
    (∫ z, panelLossDiff μ loss v w z ∂μ) = 0 := by
  unfold panelLossDiff
  have hi : Integrable (fun z ↦ loss v z-loss w z) μ := (p.integrable v.property).sub (p.integrable w.property)
  rw [integral_sub hi (integrable_const _),
    integral_sub (p.integrable v.property) (p.integrable w.property)]
  simp [populationRisk]

/-- Centered joint score for a history parameter `a` containing the anchor
choice and earlier comparison list; the observation `z` is always fresh. -/
@[expose] noncomputable def panelScore (μ : Measure Z) (loss : RowVector d → Z → ℝ)
    (v : A → H) (w : Fin k → A → H) (h : A → Z → RowVector d) (a : A) (z : Z) : RowVector (d+k) :=
  panelPack (h a z - ∫ z', h a z' ∂μ) (fun i ↦ panelLossDiff μ loss (v a) (w i a) z)

theorem measurable_panelScore (p : PopulationLossOn H μ loss 1) {v : A → H} {w : Fin k → A → H}
    {h : A → Z → RowVector d} (hv : Measurable v) (hw : ∀ i, Measurable (w i)) (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (panelScore μ loss v w h)) := by
  have hF : Measurable (fun x : H ↦ populationRisk μ loss x) :=
    p.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (fun a ↦ ∫ z, h a z ∂μ) := hh.stronglyMeasurable.integral_prod_right'.measurable
  apply measurable_panelPack (hh.sub (hm.comp measurable_fst))
  intro i
  exact ((p.joint_measurable.comp ((hv.comp measurable_fst).prodMk measurable_snd)).sub
    (p.joint_measurable.comp (((hw i).comp measurable_fst).prodMk measurable_snd))).sub
    (((hF.comp hv).sub (hF.comp (hw i))).comp measurable_fst)

omit [MeasurableSpace A] in
theorem panelScore_norm_bound (p : PopulationLossOn H μ loss 1) (v : A → H) (w : Fin k → A → H)
    (h : A → Z → RowVector d) (hh : ∀ a z, ‖h a z‖ ≤ 1) (a : A) :
    ∃ B : ℝ, ∀ z, ‖panelScore μ loss v w h a z‖ ≤ B := by
  let g := ∫ z, h a z ∂μ
  have hg : ‖g‖ ≤ 1 := by simpa using norm_integral_le_of_norm_le (μ := μ) (f := h a) (integrable_const (1:ℝ)) (.of_forall (hh a))
  refine ⟨Real.sqrt ((∑ _i : Fin d, (2:ℝ)^2) + ∑ i, (2*‖((v a):RowVector d)-w i a‖)^2),fun z ↦ ?_⟩
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_add]
  apply add_le_add <;> apply Finset.sum_le_sum <;> intro i _
  · simp only [panelScore,panelPack,WithLp.ofLp_toLp,Fin.append_left]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (PiLp.norm_apply_le (h a z-g) i).trans ((norm_sub_le _ _).trans (by linarith only [hh a z,hg]))
  · simp only [panelScore,panelPack,WithLp.ofLp_toLp,Fin.append_right]
    exact pow_le_pow_left₀ (norm_nonneg _) (panelLossDiff_abs_le p _ _ z) _

theorem panelScore_centered (p : PopulationLossOn H μ loss 1) {v : A → H} {w : Fin k → A → H}
    {h : A → Z → RowVector d} (hv : Measurable v) (hw : ∀ i, Measurable (w i))
    (hm : Measurable (Function.uncurry h)) (hh : ∀ a z, ‖h a z‖ ≤ 1) (a : A) :
    (∫ z, panelScore μ loss v w h a z ∂μ) = 0 := by
  obtain ⟨B,hB⟩ := panelScore_norm_bound p v w h hh a
  have hS : Integrable (panelScore μ loss v w h a) μ := Integrable.of_bound
    ((measurable_panelScore p hv hw hm).comp measurable_prodMk_left).aestronglyMeasurable B (.of_forall hB)
  have hH : Integrable (h a) μ := Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable 1 (.of_forall (hh a))
  ext i
  change EuclideanSpace.proj (𝕜 := ℝ) i (∫ z, panelScore μ loss v w h a z ∂μ) = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hS]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · change (∫ z,(panelScore μ loss v w h a z) (Fin.castAdd k j) ∂μ) = 0
    simp only [panelScore,panelPack,WithLp.ofLp_toLp,Fin.append_left,PiLp.sub_apply]
    have hi := (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hH
    have he := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hH
    change Integrable (fun z ↦ h a z j) μ at hi
    change (∫ z, h a z j ∂μ) = (∫ z, h a z ∂μ) j at he
    rw [integral_sub hi (integrable_const _),he,integral_const]
    simp
  · change (∫ z,(panelScore μ loss v w h a z) (Fin.natAdd d j) ∂μ) = 0
    simpa [panelScore,panelPack] using panelLossDiff_integral p (v a) (w j a)

omit [MeasurableSpace A] [IsProbabilityMeasure μ] in
/-- The coefficient vector `(x-v,β)` returns exactly the centered scalar
score from the manuscript, with its originally unbounded loss offset
canceling by `∑ β = 1`. No adaptation of `x` or `β` is needed here. -/
theorem panelScore_identity (v : A → H) (w : Fin k → A → H) (h : A → Z → RowVector d)
    (a : A) (x : RowVector d) (β : Fin k → ℝ) (hβ : ∑ i, β i = 1) (z : Z) :
    ⟪panelPack (x-(v a:RowVector d)) β,panelScore μ loss v w h a z⟫ =
      loss (v a) z + ⟪h a z,x-v a⟫ - ∑ i, β i*loss (w i a) z -
        (populationRisk μ loss (v a) + ⟪∫ y, h a y ∂μ,x-v a⟫) + ∑ i, β i*populationRisk μ loss (w i a) := by
  rw [panelScore,panelPack_inner,inner_sub_right,real_inner_comm (x-v a) (h a z),real_inner_comm (x-v a) (∫ y, h a y ∂μ)]
  simp_rw [panelLossDiff,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hβ,one_mul]
  ring

omit [MeasurableSpace A] in
/-- Sample support, convexity and Lipschitz continuity bound this
direction's essential score by the norm of the actual barycentric chord.
Only the fresh argument is varied; `x` may be the terminal iterate. -/
theorem panelScore_cap_chord (p : PopulationLossOn H μ loss 1) (v : A → H) (w : Fin k → A → H)
    (h : A → Z → RowVector d) (hh : ∀ a z, ‖h a z‖≤1)
    (hs : ∀ a z, RelativeSupport H (fun y ↦ loss y z) (v a) (h a z)) (a : A) (x : H)
    (β : Fin k → ℝ) (hb : ∀ i, 0 ≤ β i) (hβ : ∑ i,β i = 1)
    (hlow : ∑ i, β i*populationRisk μ loss (w i a) ≤ populationRisk μ loss (v a) + ⟪∫ y, h a y ∂μ,(x:RowVector d)-v a⟫) :
    scoreCap μ (panelScore μ loss v w h a) (panelPack ((x:RowVector d)-v a) β) ≤ ‖(x:RowVector d) - ∑ i, β i • (w i a:RowVector d)‖ := by
  obtain ⟨B,hB⟩ := panelScore_norm_bound p v w h hh a
  apply (scoreCap_iff_ae_le hB _ _).mpr
  refine Filter.Eventually.of_forall fun z ↦ ?_
  rw [panelScore_identity _ _ _ _ _ _ hβ]
  let y := ∑ i, β i • (w i a:RowVector d)
  have hym : y ∈ H := (p.sample_convex z).1.sum_mem (fun i _ ↦ hb i) hβ (fun i _ ↦ (w i a).property)
  have hj := (p.sample_convex z).map_sum_le (fun i _ ↦ hb i) hβ (fun i _ ↦ (w i a).property)
  change loss y z ≤ ∑ i, β i • loss (w i a) z at hj
  simp only [smul_eq_mul] at hj
  have hl := (le_abs_self _).trans (p.sample_lipschitz _ x.property _ hym z)
  have hplane := hs a z x x.property
  change _ ≤ ‖(x:RowVector d)-y‖
  linarith only [hlow,hj,hl,hplane]

end LastIterate.Panel
