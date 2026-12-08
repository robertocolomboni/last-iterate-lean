module
public import LastIterate.MeasurableProx
public import LastIterate.Excursion

/-! Two different updates at and after the first proposed exit: Euclidean
metric projection of the *proposed iterate*, then exact sample prox at the
current auxiliary iterate. No projection of a future sample or of a drift. -/
public section
namespace LastIterate.Localization
open MeasureTheory Set Metric
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H K : Set E}
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {G η : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem zeroObjective (hk : IsClosed K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    ProxObjective K (fun _ ↦ (0:ℝ)) :=
  ⟨hn,hk,convexOn_const _ hc,0,(LipschitzWith.const 0).lipschitzOnWith⟩

noncomputable def project (hk : IsClosed K) (hc : Convex ℝ K) (hn : K.Nonempty) (x : E) : K :=
  let o := zeroObjective hk hc hn
  ⟨o.prox 1 zero_lt_one x,(o.prox_spec zero_lt_one x).1⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem project_continuous (hk : IsClosed K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    Continuous (project hk hc hn) :=
  (continuous_induced_rng.mpr (((zeroObjective hk hc hn).prox_and_residual_lipschitz zero_lt_one).1.continuous))

omit [MeasurableSpace E] [BorelSpace E] in
theorem project_reduces (hk : IsClosed K) (hc : Convex ℝ K) (hn : K.Nonempty) (x : E) {u : E} (hu : u∈K) :
    ‖(project hk hc hn x:E)-u‖^2 + ‖(project hk hc hn x:E)-x‖^2 ≤ ‖x-u‖^2 := by
  let o := zeroObjective hk hc hn
  have h := o.prox_spec zero_lt_one x
  have h3 := proximal_three_point zero_lt_one h.1 hu o.convex h.2
  change _ ≤ ‖x-u‖^2 - ‖(project hk hc hn x:E)-u‖^2 - ‖(project hk hc hn x:E)-x‖^2 at h3
  linarith only [h3]

omit [MeasurableSpace E] [BorelSpace E] in
theorem project_fixed (hk : IsClosed K) (hc : Convex ℝ K) (hn : K.Nonempty) {x : E} (hx : x∈K) :
    (project hk hc hn x:E) = x := by
  have h := project_reduces hk hc hn x hx
  rw [sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg ((project hk hc hn x:E)-x)]))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem restrict_population (p : PopulationLossOn H μ loss G) (hs : K⊆H) (hc : Convex ℝ K) (hn : K.Nonempty) :
    PopulationLossOn K μ loss G := by
  obtain ⟨a,ha⟩ := hn
  refine ⟨p.joint_measurable.comp ((measurable_inclusion hs).comp measurable_fst |>.prodMk measurable_snd),?_,?_,
    ⟨a,ha,p.integrable (hs ha)⟩⟩
  · intro z; exact (p.sample_convex z).subset hs hc
  · intro x hx y hy z; exact p.sample_lipschitz _ (hs hx) _ (hs hy) z

omit [IsProbabilityMeasure μ] in
theorem sample_prox (p : PopulationLossOn K μ loss G) (hk : IsClosed K) (hc : Convex ℝ K)
    (hn : K.Nonempty) (hη : 0<η) (hG : 0≤G) :
    ∃ T : K × Z → K, Measurable T ∧ ∀ q, ProximalModelStep K η G q.1 (T q)
      (fun x ↦ loss x q.2) (fun x ↦ loss x q.2) := by
  let M (q : K × Z) (x : E) := loss x q.2
  have hm : Measurable (fun v : (K × Z) × K ↦ M v.1 v.2) :=
    p.joint_measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  obtain ⟨T,hT,hmodel⟩ := exists_measurable_modelStep (G:=G) hc hk hn M M Prod.fst measurable_fst hη hm
  refine ⟨T,hT,fun q ↦ (hmodel q (p.sample_convex q.2) ?_ ?_).1⟩
  · have hl : LipschitzOnWith G.toNNReal (M q) K := lipschitzOnWith_iff_dist_le_mul.mpr
        (by intro x hx y hy; simpa [M,dist_eq_norm,Real.coe_toNNReal G hG] using p.sample_lipschitz x hx y hy q.2)
    exact hl.continuousOn.lowerSemicontinuousOn
  · intro y hy
    have h := (le_abs_self _).trans (p.sample_lipschitz _ q.1.2 y hy q.2)
    rw [norm_sub_rev] at h
    exact ⟨by dsimp [M]; linarith only [h],le_refl _⟩

end LastIterate.Localization
