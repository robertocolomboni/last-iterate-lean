module
public import LastIterate.Panel.LocalScores
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Two-point drawing, with an arbitrary physical Lipschitz constant. -/
@[expose] public section
namespace LastIterate.Illustrations
open MeasureTheory Set LastIterate.Signs LastIterate.Panel
open scoped RealInnerProductSpace BigOperators
variable {d : ℕ} {Z : Type*} {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ}

noncomputable def mix (u v : RowVector d) (θ : ℝ) := θ • u+(1-θ) • v
noncomputable def score (loss : RowVector d → Z → ℝ) (h : Z → RowVector d)
    (a u v x : RowVector d) (θ : ℝ) (z : Z) :=
  loss a z+⟪h z,x-a⟫-θ*loss u z-(1-θ)*loss v z

theorem score_translate (h : Z → RowVector d) (a u v x y : RowVector d) (θ : ℝ) (z : Z) :
    score loss h a u v x θ z+⟪h z,y-x⟫=score loss h a u v y θ z := by
  have hh : ⟪h z,x-a⟫+⟪h z,y-x⟫=⟪h z,y-a⟫ := by rw [←inner_add_right];congr 1;abel
  unfold score;linarith only [hh]

theorem score_mixture (h : Z → RowVector d) {a u v : RowVector d} (hu : u∈H) (hv : v∈H)
    (hs : ∀ z,RelativeSupport H (fun y ↦ loss y z) a (h z)) {θ : ℝ} (h0 : 0≤θ) (h1 : θ≤1) (z : Z) :
    score loss h a u v (mix u v θ) θ z≤0 := by
  have he : mix u v θ-a=θ • (u-a)+(1-θ) • (v-a) := by unfold mix;module
  have hU := mul_le_mul_of_nonneg_left (hs z u hu) h0
  have hV := mul_le_mul_of_nonneg_left (hs z v hv) (sub_nonneg.mpr h1)
  rw [score,he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [hU,hV]

/-- The intermediate *signed* cap precedes Cauchy–Schwarz. No absolute-value
bound on either of the two raw losses is used. -/
theorem centered_chord_cap [MeasurableSpace Z] (μ : Measure Z) (h : Z → RowVector d)
    {a u v : RowVector d} (hu : u∈H) (hv : v∈H)
    (hs : ∀ z,RelativeSupport H (fun y ↦ loss y z) a (h z)) {G : ℝ} (hb : ∀ z,‖h z‖≤G)
    (x : RowVector d) {θ : ℝ} (h0 : 0≤θ) (h1 : θ≤1)
    (hm : 0≤∫ z,score loss h a u v x θ z ∂μ) (z : Z) :
    score loss h a u v x θ z-(∫ z',score loss h a u v x θ z' ∂μ)≤⟪h z,x-mix u v θ⟫ ∧
      ⟪h z,x-mix u v θ⟫≤G*‖x-mix u v θ‖ := by
  have hn := score_mixture h hu hv hs h0 h1 z
  have ht := score_translate (loss:=loss) h a u v (mix u v θ) x θ z
  exact ⟨by linarith only [hm,hn,ht],(real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))⟩

theorem observed_loss_comparison (h : Z → RowVector d) (a u v x y : RowVector d)
    (hy : y∈H) (hs : ∀ z,RelativeSupport H (fun w ↦ loss w z) a (h z)) (θ : ℝ) (z : Z) :
    score loss h a u v x θ z+⟪h z,y-x⟫≤loss y z-θ*loss u z-(1-θ)*loss v z := by
  rw [score_translate,score]
  linarith only [hs z y hy]

variable [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {G : ℝ}
noncomputable def packet (loss : RowVector d → Z → ℝ) (h : Z → RowVector d) (a u v : RowVector d)
    (z : Z) : RowVector (d+3) := panelPack (h z) ![loss a z,loss u z,loss v z]
noncomputable def direction (a x : RowVector d) (θ : ℝ) : RowVector (d+3) :=
  panelPack (x-a) ![1,-θ,-(1-θ)]
omit [MeasurableSpace Z] in
theorem packet_pair (h : Z → RowVector d) (a u v x : RowVector d) (θ : ℝ) (z : Z) :
    ⟪direction a x θ,packet loss h a u v z⟫=score loss h a u v x θ z := by
  rw [direction,packet,panelPack_inner,real_inner_comm (h z) (x-a)]
  simp [Fin.sum_univ_three,score];ring

theorem packet_properties (p : PopulationLossOn H μ loss G) (a u v : H) {h : Z → RowVector d}
    (hh : Measurable h) (hb : ∀ z,‖h z‖≤G) :
    Measurable (packet loss h a u v) ∧ Integrable (packet loss h a u v) μ := by
  have hm (w : H) : Measurable (loss w) :=
    p.joint_measurable.comp (measurable_const.prodMk measurable_id : Measurable (fun z : Z ↦ (w,z)))
  let f (z : Z) : Fin 3 → ℝ := ![loss a z,loss u z,loss v z]
  have hfm (i : Fin 3) : Measurable (fun z ↦ f z i) := by
    fin_cases i <;> first | exact hm a | exact hm u | exact hm v
  have hfi (i : Fin 3) : Integrable (fun z ↦ f z i) μ := by
    fin_cases i <;> first | exact p.integrable a.2 | exact p.integrable u.2 | exact p.integrable v.2
  have hi := Integrable.of_bound hh.aestronglyMeasurable G (.of_forall hb) (μ:=μ)
  let F (z : Z) := Fin.append (fun i ↦ h z i) (f z)
  have hF : Integrable F μ := Integrable.of_eval fun i ↦ Fin.addCases
    (fun j ↦ show Integrable (fun z ↦ F z (Fin.castAdd 3 j)) μ by
      simp only [F,Fin.append_left];exact (EuclideanSpace.proj (𝕜:=ℝ) j).integrable_comp hi)
    (fun j ↦ show Integrable (fun z ↦ F z (Fin.natAdd d j)) μ by
      simp only [F,Fin.append_right];exact hfi j) i
  exact ⟨measurable_panelPack hh hfm,
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+3) ↦ ℝ)).symm.toContinuousLinearMap.integrable_comp hF⟩

theorem expected_translation (p : PopulationLossOn H μ loss G) (a u v : H)
    {h : Z → RowVector d} (hh : Measurable h) (hb : ∀ z,‖h z‖≤G)
    (x y : RowVector d) (θ : ℝ) :
    (∫ z, score loss h a u v x θ z ∂μ)+⟪∫ z,h z ∂μ,y-x⟫=
      (populationRisk μ loss a+⟪∫ z,h z ∂μ,y-a⟫)-θ*populationRisk μ loss u-(1-θ)*populationRisk μ loss v := by
  have hi := Integrable.of_bound hh.aestronglyMeasurable G (.of_forall hb) (μ:=μ)
  have hm (v : RowVector d) : Integrable (fun z ↦ ⟪h z,v⟫) μ := by
    simp_rw [real_inner_comm v (h _)]
    exact (innerSL ℝ v).integrable_comp hi
  have he (v : RowVector d) : (∫ z,⟪h z,v⟫ ∂μ)=⟪∫ z,h z ∂μ,v⟫ := by
    simp_rw [real_inner_comm v (h _),real_inner_comm v (∫ z,h z ∂μ)]
    exact (innerSL ℝ v).integral_comp_comm hi
  have ha := p.integrable a.2
  have hu := (p.integrable u.2).const_mul θ
  have hv := (p.integrable v.2).const_mul (1-θ)
  unfold score populationRisk
  have hplus : Integrable (fun z ↦ loss a z+⟪h z,x-(a:RowVector d)⟫) μ := ha.add (hm (x-a))
  have hsub : Integrable (fun z ↦ loss a z+⟪h z,x-(a:RowVector d)⟫-θ*loss u z) μ := hplus.sub hu
  rw [integral_sub hsub hv,integral_sub hplus hu,integral_add ha (hm (x-a)),integral_const_mul,integral_const_mul,he]
  have hsum : ⟪∫ z,h z ∂μ,x-(a:RowVector d)⟫+⟪∫ z,h z ∂μ,y-x⟫=⟪∫ z,h z ∂μ,y-a⟫ := by
    rw [←inner_add_right];congr 1;abel
  linarith only [hsum]

end LastIterate.Illustrations
