module
public import LastIterate.ProxExistence
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! A measurable implementation of the random argmin in equation (update).
Search a fixed dense sequence in the relative interior. No continuity at
boundary points, measurable minimizer hypothesis, or standard Borel
assumption on the sample space is required. -/
public section
namespace LastIterate
open Set MeasureTheory Filter Topology Metric
open scoped Topology

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Set E}

/-- A single dense sequence works for every finite convex model, including
at feasible boundary points where the model need not be continuous. -/
theorem exists_relInterior_search (hH : Convex ℝ H) (hne : H.Nonempty) :
    ∃ a : ℕ → H, (∀ i, (a i:E) ∈ intrinsicInterior ℝ H) ∧
      ∀ (F g : E → ℝ), ConvexOn ℝ H F → Continuous g →
        ∀ x ∈ H, ∀ b, F x + g x < b → ∃ i, F (a i) + g (a i) < b := by
  let I := intrinsicInterior ℝ H
  have hI : I.Nonempty := hne.intrinsicInterior hH
  let _ : Nonempty I := hI.to_subtype
  let s := TopologicalSpace.denseSeq I
  let a (i : ℕ) : H := ⟨s i,intrinsicInterior_subset (s i).2⟩
  refine ⟨a,fun i ↦ (s i).2,?_⟩
  intro F g hF hg x hx b hb
  obtain ⟨y,hy⟩ := hI
  let mix (t : ℝ) := t • y + (1-t) • x
  let B (t : ℝ) := t*F y+(1-t)*F x+g (mix t)
  have hmix : Continuous mix := by dsimp [mix]; fun_prop
  have hc : Continuous B := ((continuous_id.mul continuous_const).add
    ((continuous_const.sub continuous_id).mul continuous_const)).add (hg.comp hmix)
  have hzero : B 0 < b := by simpa [B,mix] using hb
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), B t < b := hc.continuousWithinAt.tendsto.eventually_lt_const hzero
  have htI : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, htB⟩ := (htI.and hnear).exists
  have hsum : t+(1-t)=1 := by ring
  have hwI : mix t ∈ I := hH.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hy (subset_intrinsicClosure hx) ⟨t,1-t,ht.1,sub_pos.mpr ht.2,hsum,rfl⟩
  have hw : F (mix t)+g (mix t)< b := lt_of_le_of_lt
    (add_le_add_left (hF.2 (intrinsicInterior_subset hy) hx ht.1.le (sub_nonneg.mpr ht.2.le) hsum) _) htB
  have hC : Continuous (fun q : I ↦ F q + g q) :=
    (continuousOn_iff_continuous_domRestrict.mp hF.continuousOn_intrinsicInterior).add
      (hg.comp continuous_subtype_val)
  obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq I).exists_mem_open
    (isOpen_lt hC continuous_const) ⟨⟨_,hwI⟩,hw⟩
  exact ⟨i,hi⟩

/-- The index attaining the smallest value among the first n+1 tests.
Ties keep the earlier index. All comparisons therefore use measurable
scalar evaluations, not an uncountable argmin operation. -/
noncomputable def prefixChoice (v : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if v (n+1) < v (prefixChoice v n) then n+1 else prefixChoice v n

theorem prefixChoice_le (v : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) : v (prefixChoice v n) ≤ v i := by
  induction n with
  | zero => simp [Nat.le_zero.mp hi,prefixChoice]
  | succ n ih =>
    by_cases h : i = n+1
    · subst i; simp only [prefixChoice]
      split <;> rename_i h'
      · rfl
      · exact le_of_not_gt h'
    · have h' := ih (show i ≤ n by omega)
      simp only [prefixChoice]
      split <;> rename_i h''
      · exact h''.le.trans h'
      · exact h'

theorem measurable_prefixChoice [MeasurableSpace Ω] (v : Ω → ℕ → ℝ) (hv : ∀ i, Measurable (fun ω ↦ v ω i))
    (n : ℕ) : Measurable (fun ω ↦ prefixChoice (v ω) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have heval := measurable_from_prod_countable_left (f := fun q : Ω × ℕ ↦ v q.1 q.2) hv
    exact Measurable.ite (measurableSet_lt (hv _) (heval.comp (measurable_id.prodMk ih)))
      measurable_const ih

variable [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]

/-- A measurable update rule on the *given* sigma-field, agreeing with the
unique exact update on every realization satisfying the model hypotheses.
Even when those conditions hold only almost surely, no completion of the
learner's information and no measurability of the good set is needed. -/
theorem exists_measurable_modelStep (hH : Convex ℝ H) (hclosed : IsClosed H) (hne : H.Nonempty)
    (M loss : Ω → E → ℝ) (p : Ω → H) (hp : Measurable p) {η G : ℝ} (hη : 0 < η)
    (hm : Measurable (fun q : Ω × H ↦ M q.1 q.2)) :
    ∃ w : Ω → H, Measurable w ∧ ∀ ω,
      ConvexOn ℝ H (M ω) → LowerSemicontinuousOn (M ω) H →
      (∀ y ∈ H, loss ω (p ω) - G*‖y-(p ω:E)‖ ≤ M ω y ∧ M ω y ≤ loss ω y) →
      ProximalModelStep H η G (p ω) (w ω) (M ω) (loss ω) ∧
      ∀ y, ProximalModelStep H η G (p ω) y (M ω) (loss ω) → y = (w ω:E) := by
  classical
  let _ : CompleteSpace H := hclosed.completeSpace_coe
  let _ : Nonempty H := hne.to_subtype
  obtain ⟨a,_,ha⟩ := exists_relInterior_search hH hne
  let q (ω : Ω) (y : E) := ‖y-(p ω:E)‖^2/(2*η)
  let v (ω : Ω) (i : ℕ) := M ω (a i) + q ω (a i)
  have hv (i : ℕ) : Measurable (fun ω ↦ v ω i) :=
    (hm.comp (measurable_id.prodMk (measurable_const (a := a i)))).add
      ((((measurable_const.sub (measurable_subtype_coe.comp hp)).norm).pow_const 2).div_const _)
  let y (n : ℕ) (ω : Ω) := a (prefixChoice (v ω) n)
  have hy (n : ℕ) : StronglyMeasurable (y n) :=
    (measurable_from_nat.comp (measurable_prefixChoice v hv n)).stronglyMeasurable
  let w (ω : Ω) := limUnder atTop (fun n ↦ y n ω)
  refine ⟨w,(StronglyMeasurable.limUnder (l := atTop) hy).measurable,?_⟩
  intro ω hc hl hb
  obtain ⟨x,hx,hu⟩ := existsUnique_modelStep hη (p ω).2 hclosed hc hl hb
  let x' : H := ⟨x,hx.next_mem⟩
  have hlim : Tendsto (fun n ↦ y n ω) atTop (𝓝 x') := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hpos : 0 < ε^2/(2*η) := by positivity
    have cont : Continuous (q ω) := by dsimp [q]; fun_prop
    obtain ⟨i,hi⟩ := ha (M ω) (q ω) hc cont x hx.next_mem _ (lt_add_of_pos_right _ hpos)
    refine ⟨i, fun n hn ↦ ?_⟩
    have hsub := (prefixChoice_le (v ω) hn).trans_lt hi
    have hthree := proximal_three_point hη hx.next_mem (y n ω).2 hc hx.minimizes
    change M ω (y n ω) + q ω (y n ω) < M ω x + q ω x + ε^2/(2*η) at hsub
    dsimp only [q] at hsub
    have h2 : 0 < 2*η := by positivity
    have hgap := mul_lt_mul_of_pos_right hsub h2
    simp only [add_mul,div_mul_cancel₀ _ h2.ne'] at hgap
    rw [norm_sub_rev (p ω:E)] at hthree
    change dist (y n ω:E) x < ε
    rw [dist_eq_norm, norm_sub_rev]
    nlinarith only [hthree,hgap,norm_nonneg (x-(y n ω:E)),hε]
  have hw : w ω = x' := hlim.limUnder_eq
  rw [hw]
  exact ⟨hx,hu⟩

omit [MeasurableSpace Ω] in
/-- Finite-horizon induction with arbitrary information sigma-fields.
A rule may use the current sample but never the next one. For model bounds
that hold only a.s., the path is still measurable on the raw filtration. -/
theorem exists_adapted_model_path (hH : Convex ℝ H) (hclosed : IsClosed H)
    (x₀ : H) (m : ℕ → MeasurableSpace Ω) (hmono : Monotone m)
    (M loss : ℕ → Ω → E → ℝ) (n : ℕ) {η G : ℝ} (hη : 0 < η)
    (hm : ∀ i < n, Measurable[(m (i+1)).prod inferInstance] (fun q : Ω × H ↦ M i q.1 q.2)) :
    ∃ W : ℕ → Ω → H, (∀ ω, W 0 ω = x₀) ∧ (∀ i, Measurable[m i] (W i)) ∧
      ∀ i < n, ∀ ω, ConvexOn ℝ H (M i ω) → LowerSemicontinuousOn (M i ω) H →
        (∀ y ∈ H, loss i ω (W i ω) - G*‖y-(W i ω:E)‖ ≤ M i ω y ∧ M i ω y ≤ loss i ω y) →
        ProximalModelStep H η G (W i ω) (W (i+1) ω) (M i ω) (loss i ω) := by
  classical
  let S (i : ℕ) := {f : Ω → H // Measurable[m i] f}
  have step (i : ℕ) (p : S i) : ∃ y : S (i+1), ∀ _ : i < n, ∀ ω,
      ConvexOn ℝ H (M i ω) → LowerSemicontinuousOn (M i ω) H →
      (∀ v ∈ H, loss i ω (p.val ω) - G*‖v-(p.val ω:E)‖ ≤ M i ω v ∧ M i ω v ≤ loss i ω v) →
      ProximalModelStep H η G (p.val ω) (y.val ω) (M i ω) (loss i ω) := by
    have hp := p.2.mono (hmono (Nat.le_succ i)) le_rfl
    by_cases hi : i < n
    · let _ := m (i+1)
      obtain ⟨w,hw,hs⟩ := exists_measurable_modelStep hH hclosed ⟨x₀,x₀.2⟩ (M i) (loss i)
        p.val hp hη (G := G) (hm i hi)
      exact ⟨⟨w,hw⟩,fun _ ω hc hl hb ↦ (hs ω hc hl hb).1⟩
    · exact ⟨⟨p.val,hp⟩,fun h ↦ (hi h).elim⟩
  let W : (i : ℕ) → S i := Nat.rec (motive := S) ⟨fun _ ↦ x₀,measurable_const⟩
    (fun i p ↦ (step i p).choose)
  exact ⟨fun i ↦ (W i).val,fun _ ↦ rfl,fun i ↦ (W i).2,fun i hi ↦ (step i (W i)).choose_spec hi⟩

end LastIterate
