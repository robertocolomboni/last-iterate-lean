module
public import LastIterate.Forecast.Slope
public import LastIterate.Panel.AnchorMean

/-! A finite net of the graph of the minimal slope. The graph need
not be closed: use total boundedness, with centers on the graph. -/
public section
namespace LastIterate.Panel
open Set MeasureTheory Metric
open scoped RealInnerProductSpace

theorem finite_graph_choice {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (s : X → ℝ) (hs : Measurable s)
    (hb : ∀ x, s x ∈ Icc 0 1) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ A : Finset X, ∃ pick : X → A, Measurable pick ∧ ∀ x,
      dist x (pick x : X) ≤ r ∧ |s x - s (pick x)| ≤ t := by
  classical
  let q (x : X) := (x,s x)
  have hc : TotallyBounded (range q) := ((isCompact_univ (X:=X)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).totallyBounded.subset
    (by rintro _ ⟨x,rfl⟩; exact ⟨mem_univ _, hb x⟩)
  obtain ⟨U,hU,hfin,hcover⟩ := finite_approx_of_totallyBounded hc (min r t) (lt_min hr ht)
  have ex (x : X) : ∃ y ∈ U, dist (q x) y < min r t := by
    have h := hcover (mem_range_self x)
    simp only [Set.mem_iUnion,Metric.mem_ball] at h
    obtain ⟨y,hy,hy'⟩ := h
    exact ⟨y,hy,hy'⟩
  obtain ⟨y,hy,_⟩ := ex (Classical.arbitrary X)
  let _ : Nonempty U := ⟨⟨y,hy⟩⟩
  let _ : Finite U := hfin
  obtain ⟨e,he⟩ := exists_surjective_nat U
  have hit (x : X) : ∃ i, dist (q x) (e i).val < min r t := by
    obtain ⟨u,hu,hd⟩ := ex x
    obtain ⟨i,hi⟩ := he ⟨u,hu⟩
    exact ⟨i,by simpa [hi] using hd⟩
  let pickN x := Nat.find (hit x)
  have hm : Measurable pickN := measurable_find hit (fun i ↦ measurableSet_lt
    ((measurable_id.prodMk hs).dist measurable_const) measurable_const)
  let A := (hfin.image Prod.fst).toFinset
  let name (i : ℕ) : A := ⟨(e i).val.1,by
    apply (hfin.image Prod.fst).mem_toFinset.mpr
    exact mem_image_of_mem Prod.fst (e i).2⟩
  refine ⟨A,name ∘ pickN,(measurable_from_nat (f:=name)).comp hm,fun x ↦ ?_⟩
  let i := pickN x
  have hi : dist (q x) (e i).val < min r t := Nat.find_spec (hit x)
  have heq : (e i).val.2 = s (e i).val.1 := by
    obtain ⟨u,hu⟩ := hU (e i).2
    rw [← hu]
  rw [Prod.dist_eq,max_lt_iff] at hi
  refine ⟨hi.1.le.trans (min_le_left _ _),?_⟩
  have h := hi.2.le.trans (min_le_right _ _)
  change |s x - s (e i).val.1| ≤ t
  simpa only [q, Real.dist_eq, heq] using h

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {H : Set E} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ}

omit [FiniteDimensional ℝ E] in
theorem slope_graph_choice [CompactSpace H] [Nonempty H] {F : E → ℝ}
    (o : ProxObjective H F) (hl : LipschitzOnWith 1 F H) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ A : Finset H, ∃ pick : H → A, Measurable pick ∧ ∀ x,
      dist x (pick x : H) ≤ r ∧ |supportSlope H F x - supportSlope H F (pick x).val| ≤ t :=
  finite_graph_choice _ o.slope_measurable (fun x ↦
    ⟨Metric.infDist_nonneg, o.slope_le_lipschitz hl x⟩) hr ht

/-- Lemma panel:tangent. The selection from the fixed finite list is a
measurable function of v₀ only; all the sample fields are fixed in
advance. Both bounds hold for every w on the same selected plane. -/
theorem panel_tangent (p : PopulationLossOn H μ loss 1) (hH : Convex ℝ H)
    (hc : IsClosed H) (hb : Bornology.IsBounded H) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Finset H, ∃ pick : H → A, ∃ h : A → Z → E,
      Measurable pick ∧ (∀ a, Measurable (h a)) ∧
      (∀ a z, ‖h a z‖ ≤ 1 ∧ RelativeSupport H (fun w ↦ loss w z) a.val.val (h a z)) ∧
      ∀ x : H, dist x (pick x : H) ≤ ε ∧ ∀ w ∈ H,
        let a := (pick x).val
        let M := populationRisk μ loss a + ⟪∫ z, h (pick x) z ∂μ,w-a⟫
        M ≤ populationRisk μ loss w ∧
          populationRisk μ loss x - supportSlope H (populationRisk μ loss) x * ‖w-x‖ - 3*ε ≤ M := by
  classical
  let o := p.proxObjective zero_le_one hH hc
  let ref : H := o.nonempty.to_subtype.some
  let _ : Nonempty H := ⟨ref⟩
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc,hb⟩)
  let s (x : H) := supportSlope H (populationRisk μ loss) x
  have hs (x : H) : s x ∈ Icc 0 1 := ⟨Metric.infDist_nonneg, o.slope_le_lipschitz
    (G:=1) (by simpa using p.lipschitzOnWith zero_le_one) x⟩
  have hD := diam_nonneg (s:=H)
  let t := ε/(1+diam H)
  have ht : 0 < t := div_pos he (by linarith)
  obtain ⟨A,pick,hm,hnet⟩ := slope_graph_choice o (by simpa using p.lipschitzOnWith zero_le_one) he ht
  choose h hh hsub hplane using fun j : A ↦ anchor_mean_plane p ref hH j.val
  refine ⟨A,pick,h,hm,hh,hsub,fun x ↦ ⟨(hnet x).1,fun w hw ↦ ⟨(hplane (pick x) w hw).1,?_⟩⟩⟩
  let a := (pick x).val
  have hd : ‖(x:E)-a‖ ≤ ε := by simpa only [Subtype.dist_eq,dist_eq_norm] using (hnet x).1
  have hslope : s a ≤ s x+t := by linarith only [(abs_le.mp (hnet x).2).1]
  have df : populationRisk μ loss x - populationRisk μ loss a ≤ ε := by
    have hh' := (le_abs_self _).trans (p.abs_risk_sub_le x.2 a.2)
    linarith only [hh',hd]
  have dw : ‖w-(a:E)‖ ≤ diam H := by simpa only [dist_eq_norm] using dist_le_diam_of_mem hb hw a.2
  have tri : ‖w-(a:E)‖ ≤ ‖w-(x:E)‖+ε := by
    have hh := dist_triangle w (x:E) a
    simp only [dist_eq_norm] at hh
    linarith only [hh,hd]
  have hb1 := mul_le_mul_of_nonneg_right hslope (norm_nonneg (w-(a:E)))
  have hb2 := mul_le_mul_of_nonneg_left tri (hs x).1
  have hb3 := mul_le_mul_of_nonneg_left dw ht.le
  have hb4 := mul_le_mul_of_nonneg_right (hs x).2 he.le
  have ht' : t*(1+diam H) = ε := div_mul_cancel₀ _ (by linarith)
  have hlow := (hplane (pick x) w hw).2
  change -(s a)*‖w-(a:E)‖ ≤ _ at hlow
  change populationRisk μ loss x - s x*‖w-x‖-3*ε ≤ populationRisk μ loss a+_
  nlinarith only [df,hb1,hb2,hb3,hb4,ht',ht.le,hlow]

end LastIterate.Panel
