module
public import LastIterate.OraclePanel.Score
/-! A common measurable sign event for the entire family of terminal
chords and nonnegative weights. The cap is continuous in the direction
even though positive slacks may have unbounded support. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped RealInnerProductSpace BigOperators Topology
variable {d k r N : ℕ}
abbrev Setup (d k r : ℕ) := Packet d k × (Fin r → ℕ)
noncomputable def weights (b : Fin k → ℝ) (i : Fin k) : ℝ := max 0 (b i)
noncomputable def coeff (a : Packet d k) := panelPack a.1 (weights a.2)
noncomputable def limit (g : RowVector d) (m : Fin k → ℝ) (a : Packet d k) := cap g m a.1 (weights a.2)
noncomputable def blockScores (u : Setup d k r) (a : Fin N → Packet d k) (i : Fin r) : RowVector (d+k) :=
  suffixValue (fun j (_ : Unit) ↦ centered u.1.1 u.1.2 (a j)) (u.2 i) ()
noncomputable def failure (d k r N : ℕ) (b : ℝ) : Set (Setup d k r × (Fin N → Packet d k)) :=
  {q | ∃ a,weakPassCount (blockScores q.1 q.2) (coeff a) (limit q.1.1.1 q.1.1.2 a)<b}

theorem continuous_coeff : Continuous (coeff (d:=d) (k:=k)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+k) ↦ ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left];fun_prop
  · simp only [Fin.append_right,weights];fun_prop

theorem continuous_limit (g : RowVector d) (m : Fin k → ℝ) : Continuous (limit g m) := by
  unfold limit cap weights
  fun_prop

theorem open_bad (g : RowVector d) (m : Fin k → ℝ) (x : Fin r → RowVector (d+k)) (b : ℝ) :
    IsOpen {a : Packet d k | weakPassCount x (coeff a) (limit g m a)<b} := by
  classical
  let D (i : Fin r) := {a : Packet d k | -limit g m a≤⟪coeff a,x i⟫}
  have hclosed i : IsClosed (D i) := isClosed_le (continuous_limit g m).neg (continuous_coeff.inner continuous_const)
  let I (i : Fin r) (a : Packet d k) : ℝ := if a∈D i then 1 else 0
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have ht i : ∀ᶠ a' in 𝓝 a,I i a'≤I i a := by
    by_cases h : a∈D i
    · filter_upwards with y;simp [I,h];split <;> norm_num
    · filter_upwards [(hclosed i).isOpen_compl.mem_nhds h] with y hy;simp [I,h,show y∉D i from hy]
  filter_upwards [eventually_all.mpr ht] with a' hall
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hall i)).trans_lt ha

theorem block_measurable (i : Fin r) : Measurable (fun q : Setup d k r × (Fin N → Packet d k) ↦ blockScores q.1 q.2 i) := by
  simp only [blockScores,suffixValue,Finset.sum_filter]
  apply Finset.measurable_fun_sum;intro j _
  have hm : Measurable (fun q : Setup d k r × (Fin N → Packet d k) ↦ centered q.1.1.1 q.1.1.2 (q.2 j)) :=
    measurable_panelPack (by fun_prop) (fun i ↦ by fun_prop)
  apply hm.ite _ measurable_const
  exact measurableSet_le (measurable_const.sub (((measurable_pi_apply i).comp measurable_snd).comp measurable_fst)) measurable_const

theorem measurable_failure (d k r N : ℕ) (b : ℝ) : MeasurableSet (failure d k r N b) := by
  classical
  let D := TopologicalSpace.denseSeq (Packet d k)
  let E j := {p : Setup d k r × (Fin N → Packet d k) | weakPassCount (blockScores p.1 p.2) (coeff (D j)) (limit p.1.1.1 p.1.1.2 (D j))<b}
  have he j : MeasurableSet (E j) := by
    apply measurableSet_lt _ measurable_const
    apply Finset.measurable_fun_sum;intro i _
    apply measurable_const.ite _ measurable_const
    have hlim : Measurable (fun p : Setup d k r × (Fin N → Packet d k) ↦ limit p.1.1.1 p.1.1.2 (D j)) := by
      unfold limit cap;fun_prop
    exact measurableSet_le hlim.neg ((innerSL ℝ (coeff (D j))).continuous.measurable.comp (block_measurable i))
  have eq : failure d k r N b=⋃ j,E j := by
    ext p;constructor
    · rintro ⟨a,ha⟩
      obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq (Packet d k)).exists_mem_open
        (open_bad p.1.1.1 p.1.1.2 (blockScores p.1 p.2) b) ⟨a,ha⟩
      exact mem_iUnion.mpr ⟨j,hj⟩
    · intro hp;obtain ⟨j,hj⟩ := mem_iUnion.mp hp;exact ⟨D j,hj⟩
  rw [eq];exact MeasurableSet.iUnion he

theorem failure_section {ν : Measure (Packet d k)} [IsProbabilityMeasure ν] (u : Setup d k r)
    (S : LawSpec ν u.1.1 u.1.2) {c C γ : ℝ} {Q : ℕ} (hs : OneSidedSignConclusions.{0} c C γ Q)
    {t : ℝ} (ht : 1≤t) (hK : GeometricSchedule Q t u.2) (hn : ∀ i,u.2 i≤N) (hr : C*((d+k:ℕ)+1:ℝ)≤r) :
    (Measure.pi (fun _ : Fin N ↦ ν)).real (Prod.mk u ⁻¹' failure d k r N (γ*r))≤exp (-c*r) := by
  let Y := centered u.1.1 u.1.2
  let μ := ν.map Y
  let P := Measure.pi (fun _ : Fin N ↦ ν)
  let X (j : Fin N) (y : Fin N → Packet d k) := Y (y j)
  have hm := centered_measurable u.1.1 u.1.2
  have hp : MeasurePreserving Y ν μ := ⟨hm,rfl⟩
  let : IsProbabilityMeasure μ := hp.hasLaw.isProbabilityMeasure_iff.mp inferInstance
  have hX j : HasLaw (X j) μ P := hp.comp_hasLaw (measurePreserving_eval (fun _ : Fin N ↦ ν) j).hasLaw
  have hI : iIndepFun X P := iIndepFun_pi (fun _ ↦ hm.aemeasurable)
  have hY : Integrable id μ := (hp.integrable_comp aestronglyMeasurable_id).mp S.integrable
  have hmean : (∫ x,x ∂μ)=0 := hp.hasLaw.integral_eq.symm.trans S.centered_mean
  obtain ⟨D,_,hD,hgood⟩ := hs.reversedSuffixes hI hX hY hmean ht u.2 hK hn hr
  refine (measureReal_mono (μ:=P) (s₂:=D) ?_).trans hD
  intro z hz
  by_contra hh
  obtain ⟨a,ha⟩ := hz
  have hcap := S.projected_cap a.1 (weights a.2) (fun i ↦ le_max_left ..)
  have h := hgood z hh (coeff a) (hcap.trans_lt (EReal.coe_lt_top _))
  have hb := h.trans (weakPassCount_ge_signDateCount _ _ hcap)
  exact (not_lt_of_ge hb) ha

theorem all_weights {u : Setup d k r} {z : Fin N → Packet d k} {b : ℝ} (he : (u,z)∉failure d k r N b)
    (p : RowVector d) (β : Fin k → ℝ) (hb : ∀ i,0≤β i) :
    b≤weakPassCount (blockScores u z) (panelPack p β) (cap u.1.1 u.1.2 p β) := by
  have hs : weights β=β := funext fun i ↦ max_eq_right (hb i)
  simpa only [coeff,limit,hs] using (le_of_not_gt (fun h ↦ he ⟨(p,β),h⟩) :
    b≤weakPassCount (blockScores u z) (coeff (p,β)) (limit u.1.1 u.1.2 (p,β)))
end LastIterate.OraclePanel
