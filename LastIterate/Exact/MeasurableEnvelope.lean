module
public import LastIterate.Exact.Envelope
public import LastIterate.PopulationRisk
import Mathlib.Analysis.SpecificLimits.Basic

/-! Joint measurability uses no structure on the observation space besides
its sigma-field: a countable dense test set for the envelope, then real
coordinate difference quotients for the ambient gradient. -/
@[expose] public section
namespace LastIterate.Exact
open Set Real Filter Refinement MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E}
    {μ : Measure Z} {loss : E → Z → ℝ} {G η : ℝ}

structure EnvelopeData (H : Set E) (μ : Measure Z) (loss : E → Z → ℝ) (G : ℝ) where
  data : PopulationLossOn H μ loss G
  closed : IsClosed H
  bound_nonneg : 0≤G

namespace EnvelopeData
variable (P : EnvelopeData H μ loss G)

include P in
omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem sampleLip (z : Z) : LipschitzOnWith G.toNNReal (fun x ↦ loss x z) H := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,Real.coe_toNNReal G P.bound_nonneg] using P.data.sample_lipschitz x hx y hy z

include P in
omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem obj (z : Z) : ProxObjective H (fun x ↦ loss x z) :=
  ⟨⟨P.data.anchor.choose,P.data.anchor.choose_spec.1⟩,P.closed,P.data.sample_convex z,G.toNNReal,P.sampleLip z⟩

def env (hη : 0<η) (x : E) (z : Z) := moreau (P.obj z) η hη x
def gr (hη : 0<η) (x : E) (z : Z) := grad (P.obj z) hη x

theorem env_joint (hη : 0<η) : Measurable (fun q : E × Z ↦ P.env hη q.1 q.2) := by
  let _ : Nonempty H := ⟨⟨P.data.anchor.choose,P.data.anchor.choose_spec.1⟩⟩
  let a := denseSeq H
  let Q (q : E × Z) (u : H) := loss u q.2+‖q.1-(u:E)‖^2/(2*η)
  have hm (i : ℕ) : Measurable (fun q : E × Z ↦ Q q (a i)) :=
    (P.data.joint_measurable.comp (measurable_const.prodMk measurable_snd)).add
      (((measurable_fst.sub measurable_const).norm.pow_const 2).div_const _)
  apply measurable_of_Iio
  intro b
  have he : (fun q : E × Z ↦ P.env hη q.1 q.2) ⁻¹' Iio b=⋃ i : ℕ,{q | Q q (a i)<b} := by
    ext q
    simp only [mem_preimage,mem_Iio,mem_iUnion,mem_ofPred_eq]
    constructor
    · intro hx
      let u : H := ⟨(P.obj q.2).prox η hη q.1,((P.obj q.2).prox_spec hη q.1).1⟩
      have hval : Q q u=P.env hη q.1 q.2 := by
        rw [env,moreau,(P.obj q.2).proxDisplacement_eq hη]
      have hcont : Continuous (Q q) := (P.sampleLip q.2).continuousOn.domRestrict.add
        (((continuous_const.sub continuous_subtype_val).norm.pow 2).div_const _)
      exact (denseRange_denseSeq H).exists_mem_open (isOpen_lt hcont continuous_const) ⟨u,hval.trans_lt hx⟩
    · rintro ⟨i,hi⟩
      exact (moreau_test (P.obj q.2) hη q.1 (a i).2).trans_lt hi
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt (hm i) measurable_const

theorem gr_coord_measurable (hη : 0<η) (v : E) :
    Measurable (fun q : E × Z ↦ ⟪P.gr hη q.1 q.2,v⟫) := by
  let δ (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  let V (i : ℕ) (q : E × Z) := (P.env hη (q.1+δ i • v) q.2-P.env hη q.1 q.2)/δ i
  have hm (i : ℕ) : Measurable (V i) := (((P.env_joint hη).comp
    ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub (P.env_joint hη)).div_const _
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro q
  let g := P.gr hη q.1 q.2
  have hb (i : ℕ) : 0≤V i q-⟪g,v⟫ ∧ V i q-⟪g,v⟫≤δ i*(‖v‖^2/(2*η)) := by
    have hi : 0<δ i := by dsimp [δ]; positivity
    have hr := (envelope_remainder (P.obj q.2) hη q.1 (q.1+δ i • v)).2
    have hl := envelope_support (P.obj q.2) hη q.1 (q.1+δ i • v)
    simp only [add_sub_cancel_left,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hi,mul_pow] at hr hl
    change P.env hη q.1 q.2+δ i*⟪g,v⟫≤P.env hη (q.1+δ i • v) q.2 at hl
    change P.env hη (q.1+δ i • v) q.2-P.env hη q.1 q.2-δ i*⟪g,v⟫≤_ at hr
    change 0≤(_-_)/δ i-_ ∧ (_-_)/δ i-_≤_
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ hi).mpr (by linarith only [hl]))
    · apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hi).mpr
      field_simp at hr ⊢
      linarith only [hr]
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hz' : Tendsto (fun i ↦ δ i*(‖v‖^2/(2*η))) atTop (𝓝 0) := by
    simpa only [zero_mul] using hz.mul_const (‖v‖^2/(2*η))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=⟪g,v⟫))
    (by simpa only [zero_add] using hz'.add_const ⟪g,v⟫)
    (Eventually.of_forall fun i ↦ by linarith only [(hb i).1])
    (Eventually.of_forall fun i ↦ by linarith only [(hb i).2])

theorem gr_joint (hη : 0<η) : Measurable (fun q : E × Z ↦ P.gr hη q.1 q.2) := by
  let b := stdOrthonormalBasis ℝ E
  have hr (q : E × Z) : P.gr hη q.1 q.2=∑ i,⟪P.gr hη q.1 q.2,b i⟫ • b i := by
    simpa only [real_inner_comm (P.gr hη q.1 q.2)] using (b.sum_repr' (P.gr hη q.1 q.2)).symm
  simp_rw [funext hr]
  exact Finset.measurable_sum _ fun i _ ↦ (P.gr_coord_measurable hη (b i)).smul_const _

end EnvelopeData
end
end LastIterate.Exact
