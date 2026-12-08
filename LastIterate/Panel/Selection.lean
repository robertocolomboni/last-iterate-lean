module
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-! Compact-valued measurable selection and the measurable maximum used at
a fixed anchor. The parameter space in the selection lemma is only measurable.
No selection principle is added to the kernel. -/
public section
namespace LastIterate.Panel
open Set MeasureTheory Metric TopologicalSpace Filter
open scoped Topology

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Measurable closed-set hitting implies an actual measurable selector.
Successive dense centers hit the fiber at geometrically shrinking radii;
they need not themselves belong to it. -/
theorem selector_of_closed_hits [Nonempty Y] (F : X → Set Y)
    (hne : ∀ x, (F x).Nonempty) (hc : ∀ x, IsClosed (F x))
    (hit : ∀ C : Set Y, IsClosed C → MeasurableSet {x | (F x ∩ C).Nonempty}) :
    ∃ g : X → Y, Measurable g ∧ ∀ x, g x ∈ F x := by
  classical
  let a := denseSeq Y
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let hits (n k : ℕ) := {x | (F x ∩ closedBall (a k) (r n)).Nonempty}
  have hhit n k : MeasurableSet (hits n k) := hit _ isClosed_closedBall
  have near (y : Y) n : ∃ k, dist (a k) y < r n := by
    obtain ⟨k,hk⟩ := (denseRange_denseSeq Y).exists_mem_open isOpen_ball
      (show (ball y (r n)).Nonempty from ⟨y,mem_ball_self (hr n)⟩)
    exact ⟨k,hk⟩
  let S (n : ℕ) := {g : X → Y // Measurable g ∧ ∀ x, ∃ y ∈ F x, dist (g x) y ≤ r n}
  have hbase (x : X) : ∃ k, x ∈ hits 0 k := by
    obtain ⟨y,hy⟩ := hne x
    obtain ⟨k,hk⟩ := near y 0
    exact ⟨k,y,hy,by simpa only [mem_closedBall,dist_comm y] using hk.le⟩
  let g₀ (x : X) := a (Nat.find (hbase x))
  have h₀ : ∀ x, ∃ y ∈ F x, dist (g₀ x) y ≤ r 0 := by
    intro x
    obtain ⟨y,hy,hb⟩ := Nat.find_spec (hbase x)
    exact ⟨y,hy,by simpa only [g₀,mem_closedBall,dist_comm y] using hb⟩
  let base : S 0 := ⟨g₀, measurable_from_nat.comp (measurable_find hbase (hhit 0)),h₀⟩
  have step (n : ℕ) (g : S n) : ∃ h : S (n+1), ∀ x, dist (g.val x) (h.val x) ≤ r n+r (n+1) := by
    let good (x : X) (k : ℕ) := x ∈ hits (n+1) k ∧ dist (g.val x) (a k) ≤ r n+r (n+1)
    have hgood (x : X) : ∃ k, good x k := by
      obtain ⟨y,hy,hclose⟩ := g.2.2 x
      obtain ⟨k,hk⟩ := near y (n+1)
      have hk' : dist y (a k) ≤ r (n+1) := by simpa only [dist_comm y] using hk.le
      exact ⟨k,⟨y,hy,hk'⟩,(dist_triangle _ y _).trans (add_le_add hclose hk')⟩
    have hm (k : ℕ) : MeasurableSet {x | good x k} :=
      (hhit (n+1) k).inter (measurableSet_le (g.2.1.dist measurable_const) measurable_const)
    let h (x : X) := a (Nat.find (hgood x))
    refine ⟨⟨h,measurable_from_nat.comp (measurable_find hgood hm),?_⟩,fun x ↦ (Nat.find_spec (hgood x)).2⟩
    intro x
    obtain ⟨y,hy,hb⟩ := (Nat.find_spec (hgood x)).1
    exact ⟨y,hy,by simpa only [h,mem_closedBall,dist_comm y] using hb⟩
  let s : (n : ℕ) → S n := Nat.rec (motive := S) base fun n g ↦ (step n g).choose
  have conv (x : X) : ∃ y, Tendsto (fun n ↦ (s n).val x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
    intro n
    have h := (step n (s n)).choose_spec x
    change dist ((s n).val x) ((s (n+1)).val x) ≤ r n+r (n+1) at h
    refine h.trans ?_
    dsimp [r]; rw [pow_succ]; linarith only [show 0 ≤ (1/2:ℝ)^n by positivity]
  let g (x : X) := (conv x).choose
  have hg (x) : Tendsto (fun n ↦ (s n).val x) atTop (𝓝 (g x)) := (conv x).choose_spec
  refine ⟨g, measurable_of_tendsto_metrizable (fun n ↦ (s n).2.1) (tendsto_pi_nhds.mpr hg), ?_⟩
  intro x
  choose u hu hd using fun n ↦ (s n).2.2 x
  have hzero : Tendsto (fun n ↦ dist ((s n).val x) (u n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) hd (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num))
  exact (hc x).mem_of_tendsto ((hg x).congr_dist hzero) (.of_forall hu)

/-- A measurable maximizer of a fixed continuous test function over each
fiber. Rational levels distinguish unequal maxima. In particular this does
not assume that the maximizer multifunction still has a closed graph. -/
theorem measurable_max_of_closed_hits [Nonempty Y] (F : X → Set Y) (hne : ∀ x, (F x).Nonempty)
    (hc : ∀ x, IsClosed (F x))
    (hit : ∀ C : Set Y, IsClosed C → MeasurableSet {x | (F x ∩ C).Nonempty})
    (φ : Y → ℝ) (hφ : Continuous φ) :
    ∃ g : X → Y, Measurable g ∧ ∀ x, g x ∈ F x ∧ IsMaxOn φ (F x) (g x) := by
  let M (x : X) := F x ∩ {y | IsMaxOn φ (F x) y}
  have hM (x : X) : (M x).Nonempty := by
    obtain ⟨y,hy,hm⟩ := (hc x).isCompact.exists_isMaxOn (hne x) hφ.continuousOn
    exact ⟨y,hy,hm⟩
  have hMc (x : X) : IsClosed (M x) := by
    apply (hc x).inter
    have he : {y | IsMaxOn φ (F x) y} = ⋂ w ∈ F x, {y | φ w ≤ φ y} := by
      ext y; simp [isMaxOn_iff]
    rw [he]; exact isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const hφ
  apply selector_of_closed_hits M hM hMc
  intro C hC
  let level (r : ℚ) := {y | (r:ℝ) ≤ φ y}
  have hlevel (r) : IsClosed (level r) := isClosed_le continuous_const hφ
  have he : {x | (M x ∩ C).Nonempty} =
      {x | (F x ∩ C).Nonempty} ∩ ⋂ r : ℚ,
        ({x | (F x ∩ level r).Nonempty}ᶜ ∪ {x | (F x ∩ (C ∩ level r)).Nonempty}) := by
    ext x
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff]
    constructor
    · rintro ⟨y,⟨hy,hm⟩,hyC⟩
      refine ⟨⟨y,hy,hyC⟩,fun r ↦ ?_⟩
      by_cases h : (F x ∩ level r).Nonempty
      · obtain ⟨w,hw,hr⟩ := h
        exact Or.inr ⟨y,hy,hyC,le_trans hr (isMaxOn_iff.mp hm w hw)⟩
      · exact Or.inl h
    · rintro ⟨hn,hh⟩
      obtain ⟨y,hy,hm⟩ := ((hc x).inter hC).isCompact.exists_isMaxOn hn hφ.continuousOn
      refine ⟨y,⟨hy.1,isMaxOn_iff.mpr (fun w hw ↦ ?_)⟩,hy.2⟩
      by_contra! hbad
      obtain ⟨r,hyr,hrw⟩ := exists_rat_btwn hbad
      obtain ⟨u,hu,huC,hur⟩ := (hh r).resolve_left (not_not_intro ⟨w,hw,hrw.le⟩)
      exact (not_le.mpr hyr) (le_trans hur (isMaxOn_iff.mp hm u ⟨hu,huC⟩))
  rw [he]
  exact (hit C hC).inter (MeasurableSet.iInter fun r ↦
    (hit _ (hlevel r)).compl.union (hit _ (hC.inter (hlevel r))))

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The compact-factor projection theorem verifies closed-set hits on the
raw Borel sigma-field, with no completion or universal measurability step. -/
theorem closed_hits_of_compact_graph [TopologicalSpace X] [OpensMeasurableSpace X] (F : X → Set Y)
    (hg : IsClosed {q : X × Y | q.2 ∈ F q.1}) (C : Set Y) (hC : IsClosed C) :
    MeasurableSet {x | (F x ∩ C).Nonempty} := by
  have hc := isClosedMap_fst_of_compactSpace _ (hg.inter (hC.preimage continuous_snd))
  have he : Prod.fst '' ({q : X × Y | q.2 ∈ F q.1} ∩ Prod.snd ⁻¹' C) =
      {x | (F x ∩ C).Nonempty} := by
    ext x
    constructor
    · rintro ⟨⟨_,y⟩,⟨hy,hc⟩,rfl⟩; exact ⟨y,hy,hc⟩
    · rintro ⟨y,hy,hc⟩; exact ⟨(x,y),⟨hy,hc⟩,rfl⟩
  exact he ▸ hc.measurableSet

end LastIterate.Panel
