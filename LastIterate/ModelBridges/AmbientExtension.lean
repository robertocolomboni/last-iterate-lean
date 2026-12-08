module
public import LastIterate.Panel.Extension
public import LastIterate.ProximalOrbit

/-! Section 3, p.4: the actual sample loss on a nonempty feasible domain
admits a jointly measurable convex G-Lipschitz extension to the ambient
space. No compactness of H, lower bound on the sample loss or structure
on the sample space beyond measurability is needed. -/
public section
namespace LastIterate
open Set MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z]
    {H : Set E} {loss : E → Z → ℝ} {G : ℝ} {μ : Measure Z}

@[expose] noncomputable def ambientLoss (H : Set E) (loss : E → Z → ℝ) (G : ℝ) (x : E) (z : Z) : ℝ :=
  G * Panel.extendUnit H (fun u ↦ loss u z / G) x

theorem PopulationLossOn.unit_sample_lipschitz (p : PopulationLossOn H μ loss G)
    (hG : 0<G) (z : Z) : LipschitzWith 1 (fun u : H ↦ loss u z / G) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos hG]
  apply (div_le_iff₀ hG).mpr
  rw [show dist u v=‖(u:E)-v‖ from dist_eq_norm _ _]
  rw [mul_comm]
  exact p.sample_lipschitz u u.2 v v.2 z

theorem PopulationLossOn.unit_sample_convex (p : PopulationLossOn H μ loss G)
    (hG : 0<G) (z : Z) : ConvexOn ℝ H (fun x ↦ loss x z/G) := by
  refine ⟨(p.sample_convex z).1,?_⟩
  intro x hx y hy a b ha hb hab
  change loss (a•x+b•y) z/G≤a*(loss x z/G)+b*(loss y z/G)
  calc
    _ ≤ (a*loss x z+b*loss y z)/G :=
      div_le_div_of_nonneg_right ((p.sample_convex z).2 hx hy ha hb hab) hG.le
    _ = _ := by ring

theorem PopulationLossOn.ambient_loss_agrees (p : PopulationLossOn H μ loss G)
    (hG : 0<G) {x : E} (hx : x∈H) (z : Z) :
    ambientLoss H loss G x z=loss x z := by
  rw [ambientLoss,show Panel.extendUnit H (fun u ↦ loss u z/G) x=loss x z/G from
    Panel.extend_agrees (p.unit_sample_lipschitz hG z) (⟨x,hx⟩:H)]
  field_simp

theorem PopulationLossOn.ambient_loss_convex_lip (p : PopulationLossOn H μ loss G)
    (hG : 0<G) (z : Z) :
    ConvexOn ℝ univ (fun x ↦ ambientLoss H loss G x z) ∧
      ∀ x y : E,|ambientLoss H loss G x z-ambientLoss H loss G y z|≤G*‖x-y‖ := by
  obtain ⟨r,hr,_⟩ := p.anchor
  let _ : Nonempty H := ⟨⟨r,hr⟩⟩
  let F := Panel.extendUnit H (fun u ↦ loss u z/G)
  have hconv : ConvexOn ℝ univ F := Panel.extend_convex (p.unit_sample_convex hG z)
    (p.unit_sample_lipschitz hG z)
  have hlip : LipschitzWith 1 F := Panel.extend_lipschitz (p.unit_sample_lipschitz hG z)
  refine ⟨⟨convex_univ,?_⟩,?_⟩
  · intro x hx y hy a b ha hb hab
    change G*F (a•x+b•y)≤a*(G*F x)+b*(G*F y)
    calc
      _ ≤ G*(a*F x+b*F y) := mul_le_mul_of_nonneg_left (hconv.2 hx hy ha hb hab) hG.le
      _ = _ := by ring
  · intro x y
    have h := hlip.dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm] at h
    change |G*F x-G*F y|≤G*‖x-y‖
    rw [← mul_sub,abs_mul,abs_of_pos hG]
    exact mul_le_mul_of_nonneg_left h hG.le

variable [BorelSpace E] [SecondCountableTopology E]

omit [BorelSpace E] in
/-- The same infimum is obtained on a fixed countable dense sequence in H,
uniformly for all x and z, including when H is unbounded. -/
theorem PopulationLossOn.dense_ambient_formula [Nonempty H]
    (p : PopulationLossOn H μ loss G) (hG : 0<G) (x : E) (z : Z) :
    Panel.extendUnit H (fun u ↦ loss u z/G) x =
      ⨅ i : ℕ,loss (denseSeq H i) z/G+dist x (denseSeq H i:E) := by
  let f (u : H) := loss u z/G+dist x (u:E)
  let a := denseSeq H
  have hl := p.unit_sample_lipschitz hG z
  obtain ⟨b,hb⟩ := Panel.extend_family_bdd hl (a 0) x
  have hbd : BddBelow (range (fun i ↦ f (a i))) := ⟨b,by
    rintro _ ⟨i,rfl⟩
    exact hb ⟨a i,rfl⟩⟩
  change (⨅ u : H,f u) = ⨅ i,f (a i)
  apply le_antisymm
  · apply le_ciInf
    intro i
    exact Panel.extend_le_test hl x (a i)
  · apply le_ciInf
    intro u
    have hcont : Continuous f := hl.continuous.add (continuous_const.dist continuous_subtype_val)
    let S := {v : H | (⨅ i,f (a i))≤f v}
    have hclosed : IsClosed S := isClosed_le continuous_const hcont
    have htest : range a ⊆ S := by
      rintro _ ⟨i,rfl⟩
      exact ciInf_le hbd i
    exact closure_minimal htest hclosed ((denseRange_denseSeq H) u)

theorem PopulationLossOn.ambient_loss_measurable (p : PopulationLossOn H μ loss G) (hG : 0<G) :
    Measurable (fun q : E × Z ↦ ambientLoss H loss G q.1 q.2) := by
  obtain ⟨r,hr,_⟩ := p.anchor
  let _ : Nonempty H := ⟨⟨r,hr⟩⟩
  let a := denseSeq H
  have hm (i : ℕ) : Measurable (fun q : E×Z ↦ loss (a i) q.2/G+dist q.1 (a i:E)) :=
    ((p.joint_measurable.comp (measurable_const.prodMk measurable_snd)).div_const _).add
      (measurable_fst.dist measurable_const)
  have he : (fun q : E×Z ↦ ambientLoss H loss G q.1 q.2) =
      fun q ↦ G*(⨅ i : ℕ,loss (a i) q.2/G+dist q.1 (a i:E)) := by
    funext q
    rw [ambientLoss,p.dense_ambient_formula hG q.1 q.2]
  rw [he]
  exact measurable_const.mul (Measurable.iInf hm)

theorem PopulationLossOn.ambient_population (p : PopulationLossOn H μ loss G) (hG : 0<G) :
    PopulationLossOn univ μ (ambientLoss H loss G) G := by
  have hm := p.ambient_loss_measurable hG
  refine ⟨hm.comp (measurable_subtype_coe.prodMap measurable_id),fun z ↦ (p.ambient_loss_convex_lip hG z).1,
    fun x _ y _ z ↦ (p.ambient_loss_convex_lip hG z).2 x y,?_⟩
  obtain ⟨r,hr,hi⟩ := p.anchor
  exact ⟨r,mem_univ _,hi.congr (ae_of_all _ fun z ↦ (p.ambient_loss_agrees hG hr z).symm)⟩

/-- A single jointly measurable extension has all the required pointwise
properties and retains the integrable anchor. In particular, it agrees
with the original loss (not merely up to a z-dependent additive term). -/
theorem PopulationLossOn.ambient_extension (p : PopulationLossOn H μ loss G) (hG : 0<G) :
    ∃ ext : E → Z → ℝ, (∀ x∈H,∀ z,ext x z=loss x z) ∧
      Measurable (fun q : E×Z ↦ ext q.1 q.2) ∧
      PopulationLossOn univ μ ext G :=
  ⟨ambientLoss H loss G,fun _ hx z ↦ p.ambient_loss_agrees hG hx z,
    p.ambient_loss_measurable hG,p.ambient_population hG⟩
omit [BorelSpace E] [SecondCountableTopology E] in
theorem PopulationLossOn.ambient_risk_agrees (p : PopulationLossOn H μ loss G)
    (hG : 0<G) {x : E} (hx : x∈H) :
    populationRisk μ (ambientLoss H loss G) x=populationRisk μ loss x :=
  integral_congr_ae (ae_of_all _ fun z ↦ p.ambient_loss_agrees hG hx z)

section Supports
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    {K : Set V} {f : V → Z → ℝ}
/-- No bounded relative supporting vector is lost when the constraint is
made explicit in the ambient model. This does not assert that an arbitrary
ambient extension would preserve the chosen support. -/
theorem PopulationLossOn.ambient_support_of_relative
    (p : PopulationLossOn K μ f G) (hG : 0<G) {x g : V} (hx : x∈K)
    (z : Z) (hg : ‖g‖≤G) (hs : RelativeSupport K (fun v ↦ f v z) x g) :
    RelativeSupport univ (fun v ↦ ambientLoss K f G v z) x g := by
  let _ : Nonempty K := ⟨⟨x,hx⟩⟩
  intro y _
  change ambientLoss K f G x z+⟪g,y-x⟫≤ambientLoss K f G y z
  rw [p.ambient_loss_agrees hG hx z,ambientLoss,mul_comm G]
  apply (div_le_iff₀ hG).mp
  apply le_ciInf
  intro v
  have h1 := hs v v.2
  have h2 : ⟪g,y-(v:V)⟫≤G*dist y (v:V) := by
    rw [dist_eq_norm]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm g _).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
  have he : ⟪g,y-x⟫=⟪g,(v:V)-x⟫+⟪g,y-(v:V)⟫ := by
    rw [←inner_add_right,show (v:V)-x+(y-(v:V))=y-x by abel]
  rw [he]
  apply (div_le_iff₀ hG).mpr
  have ht : (f v z/G+dist y (v:V))*G=f v z+G*dist y (v:V) := by field_simp
  rw [ht]
  linarith only [h1,h2]
end Supports

end LastIterate
