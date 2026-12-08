module
public import LastIterate.Panel.SampleLaw
public import LastIterate.Panel.Selection
public import LastIterate.Forecast.Support

/-! At an arbitrary deterministic anchor choose a supporting vector of the
extended sample loss that maximizes any prescribed directional test. The
choice is Borel in the loss itself; composing with the observation never
requires the observation space to be standard Borel. -/
public section
namespace LastIterate.Panel
open Set MeasureTheory Metric
open scoped RealInnerProductSpace

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E} [CompactSpace H]
    {μ : Measure Z} {loss : E → Z → ℝ}

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem global_support_norm_le {F : E → ℝ} (hl : LipschitzWith 1 F) {a g : E}
    (hg : RelativeSupport univ F a g) : ‖g‖ ≤ 1 := by
  have h := hg (a+g) (mem_univ _)
  rw [add_sub_cancel_left,real_inner_self_eq_norm_sq] at h
  have hd := hl.dist_le_mul (a+g) a
  rw [NNReal.coe_one, one_mul,Real.dist_eq,dist_eq_norm,add_sub_cancel_left] at hd
  nlinarith only [h,(le_abs_self (F (a+g)-F a)).trans hd,sq_nonneg (‖g‖-1)]

@[expose] def supportFiber (p : PopulationLossOn H μ loss 1) (ref : H) (a : E)
    (f : sampleSpace p ref) : Set (closedBall (0:E) 1) :=
  {g | RelativeSupport univ (extendUnit H f.val) a g.val}

omit [ProperSpace E] [BorelSpace E] in
theorem supportFiber_closed_graph (p : PopulationLossOn H μ loss 1) (ref : H) (a : E) :
    IsClosed {q : sampleSpace p ref × closedBall (0:E) 1 | q.2 ∈ supportFiber p ref a q.1} := by
  let X := sampleSpace p ref × closedBall (0:E) 1
  have he (v : E) : Continuous (fun q : X ↦ extendUnit H q.1.val v) :=
    (parameterExtension_continuous p ref).comp (continuous_const.prodMk continuous_fst)
  have hg : Continuous (fun q : X ↦ (q.2:E)) := continuous_subtype_val.comp continuous_snd
  have eq : {q : X | q.2 ∈ supportFiber p ref a q.1} =
      ⋂ v : E, {q : X | extendUnit H q.1.val a + ⟪(q.2:E),v-a⟫ ≤ extendUnit H q.1.val v} := by
    ext q
    simp [supportFiber,RelativeSupport]
  rw [eq]
  exact isClosed_iInter fun v ↦ isClosed_le ((he a).add (hg.inner continuous_const)) (he v)

omit [BorelSpace E] [CompactSpace H] in
theorem supportFiber_nonempty (p : PopulationLossOn H μ loss 1) (ref : H) (hH : Convex ℝ H)
    (a : E) (f : sampleSpace p ref) : (supportFiber p ref a f).Nonempty := by
  let _ : Nonempty H := ⟨ref⟩
  let F := extendUnit H f.val
  have hl : LipschitzWith 1 F := extend_lipschitz (sampleSpace_properties p ref f).2
  have o : ProxObjective univ F := ⟨univ_nonempty,isClosed_univ,sampleSpace_extension_convex p ref hH f,
    ⟨1,hl.lipschitzOnWith⟩⟩
  obtain ⟨g,hg,hn⟩ := o.exists_support_of_lipschitz hl.lipschitzOnWith (mem_univ a)
  exact ⟨⟨g, by simpa only [mem_closedBall,dist_zero_right,NNReal.coe_one] using hn⟩,hg⟩

/-- An actual measurable maximizer over the full ambient subdifferential
(not only over a finite net or prespecified list of supports). -/
theorem exists_measurable_directional_support (p : PopulationLossOn H μ loss 1) (ref : H)
    (hH : Convex ℝ H) (a v : E) :
    ∃ g : sampleSpace p ref → E, Measurable g ∧ ∀ f,
      ‖g f‖ ≤ 1 ∧ RelativeSupport univ (extendUnit H f.val) a (g f) ∧
      ∀ s, RelativeSupport univ (extendUnit H f.val) a s → ⟪s,v⟫ ≤ ⟪g f,v⟫ := by
  let _ : Nonempty H := ⟨ref⟩
  let B := closedBall (0:E) 1
  let _ : Nonempty B := ⟨⟨0,mem_closedBall_self (by norm_num)⟩⟩
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F := supportFiber p ref a
  have hG := supportFiber_closed_graph p ref a
  have hC (f) : IsClosed (F f) := hG.preimage (continuous_const.prodMk continuous_id)
  let φ (s : B) := ⟪(s:E),v⟫
  have hφ : Continuous φ := continuous_subtype_val.inner continuous_const
  obtain ⟨s,hm,hs⟩ := measurable_max_of_closed_hits F (supportFiber_nonempty p ref hH a) hC
    (closed_hits_of_compact_graph F hG) φ hφ
  refine ⟨fun f ↦ (s f:E),measurable_subtype_coe.comp hm,fun f ↦
    ⟨by simpa only [mem_closedBall,dist_zero_right] using (s f).2,(hs f).1,?_⟩⟩
  intro g hg
  have hb := global_support_norm_le (extend_lipschitz (sampleSpace_properties p ref f).2) hg
  let u : B := ⟨g, by simpa only [B,mem_closedBall,dist_zero_right] using hb⟩
  exact isMaxOn_iff.mp (hs f).2 u hg

end LastIterate.Panel
