module
public import LastIterate.Cross.Numerical
public import LastIterate.Cross.FromLocal
public import LastIterate.Cross.ProtocolControl

/-! The local tail comparison in the manuscript. One selected numerical
configuration, one comparison protocol, and one event per actual opening.
The geometric clauses are consequences on that SAME event. -/
public section
namespace LastIterate.Manuscript
open Set Filter MeasureTheory ProbabilityTheory Real Signs Panel Panel.Commit Cross
open scoped RealInnerProductSpace
universe u v
variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    {d n Q : ℕ} {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : RowVector d → Z → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    {c₀ C γ L δ : ℝ}

/-- The literal clauses of a successful comparison. The retained set
is the actual low-risk candidate set, not the padded fallback row.
The older hull premise is stated on every previous stored hull; on
paths with nonempty retained lists these are exactly their hulls. -/
@[expose] noncomputable def PaperStageConclusions
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (x₀ : H)
    (cfg : NumericalConfig n d Q c₀ C γ (2/(η*sqrt n)) L δ)
    (g : (j : ℕ) → Data (RowVector d) (cfg.r+1) j → RowVector d)
    (i : Fin (6*d)) (s : ℕ) (w : Ω × Bank (6*d) n (cfg.r+1)) : Prop :=
  let m := 6*d
  let r := cfg.r+1
  let close := n-cutoff n Q r L
  let W' (a : ℕ) := W a ∘ (Prod.fst : Ω × Bank m n r → Ω)
  let F := populationRisk μ loss
  let Fstar := optimalRisk H μ loss
  let V := forecastValue o hη W' n
  let lev (j : Fin m) := 2*L+(j.val+1:ℝ)*cfg.h
  let τ := stageTime o hη W' n close L cfg.h
  let J := stageJ n L s
  let t := stageT n Q r L s
  let B := 4*(exp 1*4380000)*sqrt cfg.u
  let q := stageCenter o hη W m n r L i.val s w
  let K := stageK m n r i.val t w
  let U := stagePrefix g o hη x₀ W m n Q close L cfg.h i.val s w
  let row (j a : ℕ) := stageRecord o hη x₀ W m n Q r j a L cfg.h w
  let R (j : Fin i.val) : Fin r → RowVector d := row j.val (τ j.val w)
  let cap := Fstar+η*V s w+η*(cfg.h/8)
  let retained : Set (RowVector d) := {y | ∃ b,F (W' (n-K b) w)≤cap ∧ (W' (n-K b) w:RowVector d)=y}
  (∀ a,s≤a → a≤stageClose n Q r L s → |V a w-V s w|≤cfg.v) ∧
  supportSlope H F q≤B/sqrt J ∧ ‖(W' n w:RowVector d)-q‖≤B*η*sqrt J ∧
  retained.Nonempty ∧ range (row i.val s)=retained ∧
  (∀ j : Fin i.val,U j∈convexHull ℝ (range (R j))) ∧
  ((∀ (j : Fin i.val) y,y∈convexHull ℝ (range (R j)) →
      F y≤Fstar+η*(lev ⟨j.val,j.isLt.trans i.isLt⟩+2+cfg.h/8)) →
    (∀ (j : Fin i.val) y,y∈convexHull ℝ (range (R j)) → F y≤F q-η*cfg.h/2) ∧
    (∀ y∈convexHull ℝ (range U),∃ y'∈retained,
      ⟪(W' n w:RowVector d)-y,(W' n w:RowVector d)-y'⟫≤η*‖(W' n w:RowVector d)-y‖)) ∧
  (∀ j : Fin m,j≠i → τ j.val w≤close →
    τ j.val w<s ∨ stageClose n Q r L s<τ j.val w)

omit mΩ in
theorem stage_conclusions_of_outcome
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (hH : Convex ℝ H)
    (cfg : NumericalConfig n d Q c₀ C γ (2/(η*sqrt n)) L δ)
    (hQ : 0<Q) (hγ : γ≤1) (hk : cutoff n Q (cfg.r+1) L<n)
    (g : (j : ℕ) → Data (RowVector d) (cfg.r+1) j → RowVector d)
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    (i : Fin (6*d)) (s : ℕ) (hs : s≤n-cutoff n Q (cfg.r+1) L)
    (w : Ω × Bank (6*d) n (cfg.r+1)) :
    let m := 6*d
    let r := cfg.r+1
    let close := n-cutoff n Q r L
    let W' (a : ℕ) := W a ∘ (Prod.fst : Ω × Bank m n r → Ω)
    let V := forecastValue o hη W' n
    w∈stageActive o hη W' n Q r close L cfg.h cfg.z i s →
    (∀ j : Fin m,V 0 w<2*L+(j.val+1:ℝ)*cfg.h) →
    (∀ a<close,|V (a+1) w-V a w|≤2) →
    (∀ b,stageT n Q r L s≤stageK m n r i.val (stageT n Q r L s) w b) →
    stageOutcome o hη W x₀ g hg hH m n Q close L cfg.h C γ cfg.u cfg.v i.val s w →
    PaperStageConclusions o hη W x₀ cfg g i s w := by
  intro m r close W' V hactive hinit hjump hvalid hout
  unfold PaperStageConclusions
  dsimp only
  let F := populationRisk μ loss
  let Fstar := optimalRisk H μ loss
  let lev (j : Fin m) := 2*L+(j.val+1:ℝ)*cfg.h
  let τ := stageTime o hη W' n close L cfg.h
  let J := stageJ n L s
  let t := stageT n Q r L s
  let q := stageCenter o hη W m n r L i.val s w
  let K := stageK m n r i.val t w
  let U := stagePrefix g o hη x₀ W m n Q close L cfg.h i.val s w
  let points (j : Fin i.val) : H := ⟨U j,stagePrefix_mem o hη x₀ W hH g hg m n Q close L cfg.h i.val s w j⟩
  let row (j a : ℕ) := stageRecord o hη x₀ W m n Q r j a L cfg.h w
  let R (j : Fin i.val) : Fin r → RowVector d := row j.val (τ j.val w)
  let cap := Fstar+η*V s w+η*(cfg.h/8)
  let retained : Set (RowVector d) := {y | ∃ b,F (W' (n-K b) w)≤cap ∧ (W' (n-K b) w:RowVector d)=y}
  have hloc : LocalConclusions F η γ C cfg.v cfg.u (Fstar+η*V s w)
      (W' n w) K points (fun b ↦ W' (n-K b) w) := hout.2.2.2
  have hne : ∃ b,F (W' (n-K b) w)≤cap := local_exists_candidate hη hγ cfg.cap hloc
  have heq : range (row i.val s)=retained :=
    real_row_range o hη x₀ W m n Q r i.val s L cfg.h w hvalid hne
  have hday := stage_dates hQ cfg.level hk hs
  have hsi : τ i.val w=s := hactive.1
  have hvisit : V s w∈Icc (lev i) (lev i+2) := by
    have hi : firstCross V close (lev i) w=s := hsi
    have hc : firstCross V close (lev i) w≤close := by rw [hi];exact hs
    have hv := firstCross_visit (V:=V) (c:=close) (h:=lev i) (hinit i) hjump
      hc
    simpa only [hi] using hv
  have hgap (j l : Fin m) (hjl : j<l) : lev j+cfg.h≤lev l := by
    have hi : (j.val:ℝ)+1≤l.val := by exact_mod_cast hjl
    dsimp [lev];linarith only [mul_le_mul_of_nonneg_right hi cfg.gap.le]
  have hqforecast : lev i-cfg.v≤(F q-Fstar)/η := by
    have hJ : J≤n := by have hh := hday.2.2.1;change 2*J≤n-s at hh;omega
    have he : F q=Fstar+η*V (stageAnchor n L s) w := forecast_identity o hη W' hJ w
    have hv := hout.1 (stageAnchor n L s) hday.2.2.2.1 hday.2.2.2.2.1
    rw [he]
    apply (le_div_iff₀ hη).mpr
    have hb : lev i-cfg.v≤V (stageAnchor n L s) w := by linarith only [hvisit.1,(abs_le.mp hv).1]
    linarith only [mul_le_mul_of_nonneg_right hb hη.le]
  have hmem (j : Fin i.val) : U j∈convexHull ℝ (range (R j)) := by
    let cen := stageCenter o hη W m n r L
    let rr := fun j a ↦ stageRecord o hη x₀ W m n Q r j a L cfg.h
    have he := panelPrefix_on_cell g τ (stageAnchor n L) (stageClose n Q r L)
      (fun a ha ↦ (stage_dates hQ cfg.level hk ha).2.2.2.1)
      (fun a ha ↦ (stage_dates hQ cfg.level hk ha).2.2.2.2.1)
      cen rr x₀ (fun k : Fin m ↦ stageOK o hη W' n close cfg.z k.val) i hs hactive
    have hu : U j=protocolRep g τ cen rr j.val w := congrFun he j
    rw [hu]
    change repSeq g (fun a ω ↦ cen (a+1) (τ (a+1) ω) ω) (fun a ω ↦ rr a (τ a ω) ω) j.val w∈_
    rw [repSeq.eq_1]
    change _∈convexHull ℝ (range (rr j.val (τ j.val w) w))
    exact (hg j.val (cen (j.val+1) (τ (j.val+1) w) w,rr j.val (τ j.val w) w,
      fun k : Fin j.val ↦ repSeq g (fun a ω ↦ cen (a+1) (τ (a+1) ω) ω)
        (fun a ω ↦ rr a (τ a ω) ω) k.val w)).1
  refine ⟨hout.1,hout.2.1,hout.2.2.1,?_,heq,hmem,?_,?_⟩
  · obtain ⟨b,hb⟩ := hne
    exact ⟨W' (n-K b) w,⟨b,hb,rfl⟩⟩
  · intro hold
    have hrisk (j : Fin i.val) (b : Fin r) : R j b∈H ∧
        F (R j b)≤Fstar+η*(lev ⟨j.val,j.isLt.trans i.isLt⟩+2+cfg.h/8) :=
      ⟨(filteredRow o hη x₀ W' n (τ j.val w) (stageT n Q r L (τ j.val w))
        (stageK m n r j.val (stageT n Q r L (τ j.val w))) cfg.h w b).2,
        hold j _ (subset_convexHull ℝ _ (mem_range_self b))⟩
    have hold' (j : Fin i.val) : F (points j)≤Fstar+η*V s w-η*(cfg.v+C*cfg.u) := by
      have he := hold j _ (hmem j)
      have hg := hgap (⟨j.val,j.isLt.trans i.isLt⟩ : Fin m) i j.isLt
      have hlow : lev ⟨j.val,j.isLt.trans i.isLt⟩+2+cfg.h/8≤V s w-(cfg.v+C*cfg.u) := by
        linarith only [hg,hvisit.1,cfg.prior]
      exact he.trans (by linarith only [mul_le_mul_of_nonneg_left hlow hη.le])
    refine ⟨?_,?_⟩
    · intro j y hy
      exact older_hull_risk (p.convexOn hH) hη
        (hgap (⟨j.val,j.isLt.trans i.isLt⟩ : Fin m) i j.isLt)
        cfg.variation_gap hqforecast (R j) (R j) (hrisk j) (hrisk j) y (Or.inl hy)
    · intro y hy
      obtain ⟨b,hb,hch⟩ := local_hull_chord hη cfg.cap hloc hold' y hy
      exact ⟨W' (n-K b) w,⟨b,hb,rfl⟩,hch⟩
  · intro j hji hj
    rcases lt_or_gt_of_ne hji with hlt|hlt
    · left
      have hv := (hactive.2 i le_rfl).2.2 j hlt
      change stageClose n Q r L (τ j.val w)<τ i.val w at hv
      rw [hsi] at hv
      have hd := stage_dates hQ cfg.level hk hj
      exact (hd.2.2.2.1.trans hd.2.2.2.2.1).trans_lt hv
    · right
      by_contra! hn
      have hh : lev i+2+cfg.v<lev j := by linarith only [hgap i j hlt,cfg.variation_gap,cfg.gap]
      have hi : firstCross V close (lev i) w=s := hsi
      have hc := firstCross_after_interval (V:=V) (w:=w) (e:=min close (stageClose n Q r L s))
        (min_le_left ..) hh cfg.variation (hi.symm ▸ hvisit.2)
        (fun a ha hb ↦ by
          rw [hi] at ha ⊢
          exact hout.1 a ha (hb.trans (min_le_right ..)))
      exact (not_lt_of_ge (le_min hj hn)) hc

 /-- The explicit joint type evaluated at one chosen configuration.
The selector, the process and the numerical bounds in the local and
global conclusions are bound here only once. -/
@[expose] noncomputable def TailComparisonAt (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hH : Convex ℝ H) (hc : IsClosed H)
    (hQ : 0<Q) (cfg : NumericalConfig n d Q c₀ C γ (2/(η*sqrt n)) L δ) : Prop :=
      C*(cfg.v+cfg.u)/γ≤cfg.h/8 ∧ 2+cfg.v<cfg.h ∧
      16*(4*(exp 1*4380000)*sqrt cfg.u)^2/cfg.h≤1/(8*sqrt d) ∧
      (
        let o := p.proxObjective (by norm_num) hH hc
        let m := 6*d
        let close := n-cutoff n Q (cfg.r+1) L
        let P' := P.prod (bankLaw Q m n (cfg.r+1))
        let W' (a : ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (cfg.r+1) → Ω)
        let ε := (C*((cfg.r+1:ℕ)+1)*exp (-cfg.u)+C*exp (-c₀*(cfg.r+1:ℕ)))+
          exp (-cfg.u)+exp (-cfg.u)
        let R (i : Fin m) := actual_stage_run run hQ m (cfg.r+1) i.val
        let τ := stageTime o hη W' n close L cfg.h
        ε≤δ/(10*m) ∧
        ∃ g : (j : ℕ) → Data (RowVector d) (cfg.r+1) j → RowVector d,
          (∀ j,Measurable (g j)) ∧
          ∃ hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a),
          (∀ (i : Fin m) (s : ℕ),s≤close →
            ∃ B : Set (Ω × Bank m n (cfg.r+1)),MeasurableSet B ∧
              CondSmall P' ((R i).filtration s) B ε ∧
              ∀ᵐ w ∂P', w∈stageActive o hη W' n Q (cfg.r+1) close L cfg.h cfg.z i s →
                w∉B → PaperStageConclusions o hη W x₀ cfg g i s w) ∧
          (∃ D : Set (Ω × Bank m n (cfg.r+1)), MeasurableSet D ∧ P'.real D≤m*ε ∧
            ∀ᵐ w ∂P',w∉D →
              (∀ (i : Fin m) (s : ℕ),s≤close →
                w∈stageActive o hη W' n Q (cfg.r+1) close L cfg.h cfg.z i s →
                PaperStageConclusions o hη W x₀ cfg g i s w) ∧
              ((∀ i : Fin m,τ i.val w≤close ∧ w∈stageOK o hη W' n close cfg.z i.val (τ i.val w)) →
                ∀ i : Fin m,w∈stageActive o hη W' n Q (cfg.r+1) close L cfg.h cfg.z i (τ i.val w))))

set_option maxHeartbeats 1000000 in
/-- All the conclusions for any fixed certified configuration and
the common local-panel property. -/
theorem tail_comparison_at (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hH : Convex ℝ H) (hc : IsClosed H)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (hd : 0<d) (hn : 0<n)
    (hC : 0≤C) (hγ' : γ≤1) (hQ : 0<Q)
    (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (cfg : NumericalConfig n d Q c₀ C γ (2/(η*sqrt n)) L δ)
    (hk : cutoff n Q (cfg.r+1) L<n) :
    TailComparisonAt run p hη hH hc hQ cfg := by
  unfold TailComparisonAt
  refine ⟨cfg.cap,by linarith only [cfg.variation_gap,cfg.gap],cfg.local_angle,?_⟩
  intro o m close P' W' ε R τ
  let : IsProbabilityMeasure (bankLaw Q m n (cfg.r+1)) := bankLaw_probability _ _ _ hQ
  let : IsProbabilityMeasure P' := by dsimp [P'];infer_instance
  have hbound : Bornology.IsBounded H := Metric.isBounded_iff.mpr ⟨2,by
    intro x hx y hy;simpa only [dist_eq_norm] using hdiam x hx y hy⟩
  have hz : 0≤cfg.z := (mul_nonneg (by norm_num) (by positivity)).trans cfg.z_min
  obtain ⟨g,hgm,hg⟩ := commitment_maps o cfg.r
  let V := forecastValue o hη W' n
  let lev (i : Fin m) := 2*L+(i.val+1:ℝ)*cfg.h
  have hinit (w : Ω × Bank m n (cfg.r+1)) (i : Fin m) : V 0 w<lev i := by
    have he := forecast_initial_cap o hη W' hn hdiam w
    change V 0 w≤_ at he
    have hpos : 0≤(i.val+1:ℝ)*cfg.h := by positivity [cfg.gap]
    dsimp [lev];nlinarith only [he,cfg.tall,sq_nonneg (2/(η*sqrt n)),hpos]
  have hvalid (i : Fin m) (s : ℕ) (hs : s≤close) (w : Ω × Bank m n (cfg.r+1))
      (hrow : ∀ (a : BankIndex m n) (b : Fin (cfg.r+1)),
        (a.2.val+1)*Q^b.val≤bankRow (B:=Fin (cfg.r+1) → ℕ) a w b) :
      ∀ b,stageT n Q (cfg.r+1) L s≤stageK m n (cfg.r+1) i.val (stageT n Q (cfg.r+1) L s) w b := by
    let t := stageT n Q (cfg.r+1) L s
    have hday := stage_dates hQ cfg.level hk hs
    have ht : 0<t := hday.1
    have htn : t≤n := hday.2.2.2.2.2.2.1
    let a : BankIndex m n := (i,⟨t-1,by omega⟩)
    intro b
    change t≤stageK m n (cfg.r+1) i.val t w b
    rw [congrFun (congrFun (stageK_actual (Ω:=Ω) (r:=cfg.r+1) i ht htn) w) b]
    apply le_trans _ (hrow a b)
    change t≤(t-1+1)*Q^b.val
    rw [Nat.sub_add_cancel ht]
    exact Nat.le_mul_of_pos_right _ (pow_pos hQ _)
  refine ⟨cfg.split_errors.2.2,g,hgm,hg,?_,?_⟩
  · intro i s hs
    have hir : C*((d:ℝ)+i.val+2)≤(cfg.r+1:ℕ) :=
      (mul_le_mul_of_nonneg_left (by
        have hi : (i.val:ℝ)≤m := Nat.cast_le.mpr i.2.le
        linarith only [hi]) hC).trans cfg.rows
    obtain ⟨B,hB,hsmall,hgood⟩ := stage_success run p o hη hH hc hbound g hgm hg hpanel hQ cfg.level
      hz cfg.z_le cfg.order hk i s hs hir (cfg.cost s hs hk)
    refine ⟨B,hB,hsmall,?_⟩
    filter_upwards [hgood,(R i).forecast_jump p o hη,bank_support P (m:=m) (n:=n) (r:=cfg.r+1) hQ] with w hw hj hrow
    intro hi he
    exact stage_conclusions_of_outcome p o hη hH cfg hQ hγ' hk g hg i s hs w hi (hinit w)
      (fun a ha ↦ hj a (ha.trans_le (Nat.sub_le ..)))
      (hvalid i s hs w (fun a b ↦ (hrow a b).1)) (hw hi he)
  · obtain ⟨D,hD,hprob,hgood⟩ := stage_partition run p o hη hH hc hbound g hgm hg hpanel hC hQ cfg.level
      hz cfg.z_le cfg.order hk cfg.rows (fun s hs ↦ cfg.cost s hs hk)
    refine ⟨D,hD,hprob,?_⟩
    let i₀ : Fin m := ⟨0,by dsimp [m];omega⟩
    filter_upwards [hgood,(R i₀).forecast_jump p o hη,
      bank_support P (m:=m) (n:=n) (r:=cfg.r+1) hQ] with w hw hj hrow
    intro he
    have hjump : ∀ a<close,|V (a+1) w-V a w|≤2 := fun a ha ↦ hj a (ha.trans_le (Nat.sub_le ..))
    refine ⟨?_,?_⟩
    · intro i s hs hi
      exact stage_conclusions_of_outcome p o hη hH cfg hQ hγ' hk g hg i s hs w hi (hinit w) hjump
        (hvalid i s hs w (fun a b ↦ (hrow a b).1)) (hw he i ⟨s,by omega⟩ hi)
    · intro hhit
      apply all_active_of_variation V lev _ _ w cfg.v cfg.variation (fun i j hij ↦ ?_) (hinit w) hjump hhit
      · intro i hi
        exact (hw he i ⟨τ i.val w,by have := (hhit i).1;omega⟩ hi).1
      · have hi : (i.val:ℝ)+1≤j.val := by exact_mod_cast hij
        dsimp [lev];linarith only [mul_le_mul_of_nonneg_right hi cfg.gap.le,cfg.variation_gap,cfg.gap]

/-- Aux. tail comparison. Choose the numerical sign and panel
constants before the statistical experiment. For each experiment
and confidence the configurations exist, and every configuration
with these same constants has the explicit joint comparison bounds
above. In particular no panel or numerical existence theorem is a
hidden project-specific assumption of this endpoint. -/
theorem aux_tail_comparison :
    ∃ c₀ C γ : ℝ, ∃ Q : ℕ, 0<c₀ ∧ 0<C ∧ 0<γ ∧ γ≤1 ∧
      ∃ hQ : 0<Q, 8≤Q ∧
      ∀ {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z]
        {d n : ℕ} {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ]
        {loss : RowVector d → Z → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
        {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
        (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
        (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hH : Convex ℝ H) (hc : IsClosed H)
        (_ : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (_ : 0<d) (_ : 0<n) (δ : ℝ) (_ : 0<δ) (_ : δ<1),
        (∃ L : ℝ,Nonempty (NumericalConfig n d Q c₀ C γ (2/(η*sqrt n)) L δ)) ∧
        (∀ L : ℝ,∀ cfg : NumericalConfig n d Q c₀ C γ (2/(η*sqrt n)) L δ,
          C*(cfg.v+cfg.u)/γ≤cfg.h/8 ∧ 2+cfg.v<cfg.h ∧
          16*(4*(exp 1*4380000)*sqrt cfg.u)^2/cfg.h≤1/(8*sqrt d) ∧
          (cutoff n Q (cfg.r+1) L<n → TailComparisonAt run p hη hH hc hQ cfg)) := by
  obtain ⟨c₀,C,γ,Q,hc₀,hC,hγ,hQ,⟨cS,CS,hcS,_,hsign⟩,hpanel⟩ :=
    panel_local_fixed.{u,v} 4380000 (by norm_num)
  have hQ' : 0<Q := by omega
  have hγ' := hsign.gamma_le_one hcS hQ'
  obtain ⟨K,_,hcal⟩ := numerical_config hc₀ hC.le hγ hQ'
  refine ⟨c₀,C,γ,Q,hc₀,hC,hγ,hγ',hQ',hQ,?_⟩
  intro Ω Z mΩ mZ d n H μ _ loss P _ η seed W samples x₀ run p hη hH hc hdiam hd hn δ hδ hδ'
  obtain ⟨L,_,hl⟩ := hcal d n hd hn (2/(η*sqrt n)) δ hδ hδ'
  refine ⟨⟨L,hl⟩,?_⟩
  intro L cfg
  exact ⟨cfg.cap,by linarith only [cfg.variation_gap,cfg.gap],cfg.local_angle,
    fun hk ↦ tail_comparison_at run p hη hH hc hdiam hd hn hC.le hγ' hQ' hpanel cfg hk⟩

end LastIterate.Manuscript
