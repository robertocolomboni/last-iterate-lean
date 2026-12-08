module
public import LastIterate.Panel.AnchorSupports

/-! Testing a subdifferential by a direction.  Positive difference
quotients converge to its support function; no differentiability, open
domain hypothesis on the original feasible set, or second moments. -/
public section
namespace LastIterate.Panel
open Set Filter Metric
open scoped Topology RealInnerProductSpace

noncomputable def testStep (i : ℕ) : ℝ := 1/((i:ℝ)+1)

theorem testStep_pos (i : ℕ) : 0 < testStep i := by unfold testStep; positivity

@[expose] noncomputable def testQuot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (a v : E) (i : ℕ) : ℝ :=
  (F (a+testStep i • v)-F a)/testStep i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem testQuot_bound {F : E → ℝ} (hl : LipschitzWith 1 F) (a v : E) (i : ℕ) :
    |testQuot F a v i| ≤ ‖v‖ := by
  have h := hl.dist_le_mul (a+testStep i • v) a
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (testStep_pos i).le] at h
  rw [testQuot,abs_div,abs_of_pos (testStep_pos i),div_le_iff₀ (testStep_pos i),mul_comm]
  exact h

/-- Squeeze the quotient between the support at the anchor and the
support at the perturbed point. Every cluster point of the latter
supports is again a support at the anchor. -/
theorem testQuot_tendsto [ProperSpace E] {F : E → ℝ} (hc : ConvexOn ℝ univ F)
    (hl : LipschitzWith 1 F) {a g : E} (v : E) (hg : RelativeSupport univ F a g)
    (hm : ∀ s, RelativeSupport univ F a s → ⟪s,v⟫ ≤ ⟪g,v⟫) :
    Tendsto (testQuot F a v) atTop (𝓝 ⟪g,v⟫) := by
  let b (i : ℕ) := a + testStep i • v
  have hb : Tendsto b atTop (𝓝 a) := by
    have ht : Tendsto testStep atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_smul,add_zero] using (tendsto_const_nhds (x:=a)).add (ht.smul_const v)
  let o : ProxObjective univ F := ⟨univ_nonempty,isClosed_univ,hc,⟨1,hl.lipschitzOnWith⟩⟩
  choose u hu hn using fun i ↦ o.exists_support_of_lipschitz hl.lipschitzOnWith (mem_univ (b i))
  have lower (i) : ⟪g,v⟫ ≤ testQuot F a v i := by
    have h := hg (b i) (mem_univ _)
    dsimp only [b] at h
    rw [add_sub_cancel_left,real_inner_smul_right] at h
    rw [testQuot,le_div_iff₀ (testStep_pos i)]
    linarith
  have upper (i) : testQuot F a v i ≤ ⟪u i,v⟫ := by
    have h := hu i a (mem_univ _)
    dsimp only [b] at h
    rw [show a-(a+testStep i • v) = -(testStep i • v) by abel,inner_neg_right,real_inner_smul_right] at h
    rw [testQuot,div_le_iff₀ (testStep_pos i)]
    linarith
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨s,_,ms,hms,hs⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq
    (fun i ↦ (show u (ns i) ∈ closedBall (0:E) 1 by simpa using hn (ns i)))
  have hb' := hb.comp (hns.comp hms.tendsto_atTop)
  have hs' : RelativeSupport univ F a s := by
    intro w _
    apply le_of_tendsto ((hl.continuous.continuousAt.tendsto.comp hb').add
      (hs.inner (𝕜:=ℝ) ((tendsto_const_nhds (x:=w)).sub hb')))
    exact .of_forall (fun i ↦ hu (ns (ms i)) w (mem_univ _))
  have he : ⟪s,v⟫ = ⟪g,v⟫ := le_antisymm (hm s hs')
    (ge_of_tendsto' (hs.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=v)))
      (fun i ↦ (lower (ns (ms i))).trans (upper _)))
  refine ⟨ms,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i ↦ lower _) (fun i ↦ upper _)⟩
  simpa only [he,Function.comp_def] using hs.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=v))

end LastIterate.Panel
