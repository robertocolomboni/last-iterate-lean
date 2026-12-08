module
public import LastIterate.Illustrations.TwoPointSigns

/-! A conditional realization of the two-point drawing for arbitrary history-measurable
earlier observations. Subtract the same raw loss from all three loss coordinates:
this changes no qualifying projection, and makes the joint conditional exception Borel. -/
public section
namespace LastIterate.Illustrations
open MeasureTheory ProbabilityTheory Set LastIterate.Signs LastIterate.Panel
open scoped RealInnerProductSpace BigOperators
universe u
variable {d N r : ℕ} {Ω A : Type*} {Z : Type u} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {G : ℝ}

set_option maxHeartbeats 800000 in
/-- Same projection signs on the actual histories. U can encode both earlier points,
the anchor and the chosen schedule. S is the remaining fresh finite product. -/
theorem conditional_two_point_suffix {c C γ : ℝ} {Q : ℕ} (hsg : OneSidedSignConclusions.{u} c C γ Q)
    (p : PopulationLossOn H μ loss G) (a u v : A → H) (ha : Measurable a) (hu : Measurable u) (hv : Measurable v)
    (h : A → Z → RowVector d) (hh : Measurable (Function.uncurry h)) (hb : ∀ q z,‖h q z‖≤G)
    (hs : ∀ q z,RelativeSupport H (fun x ↦ loss x z) (a q) (h q z))
    (U : Ω → A) (hm : m≤mΩ) (hU : Measurable[m] U) (S : Ω → Fin N → Z) (hS : Measurable S)
    (hind : Indep m (MeasurableSpace.comap S inferInstance) P) (hlaw : P.map S=Measure.pi (fun _ : Fin N ↦ μ))
    (k : A → Fin r → ℕ) (hk : Measurable k)
    (hd : ∀ᵐ ω ∂P,∃ t,1≤t ∧ GeometricSchedule Q t (k (U ω)) ∧ ∀ b,k (U ω) b≤N)
    (hr : C*((d+3:ℕ)+1:ℝ)≤r) :
    ∃ B : Set Ω,MeasurableSet B ∧ (P[B.indicator (fun _ ↦ (1:ℝ)) | m]≤ᵐ[P] fun _ ↦ Real.exp (-c*r)) ∧
      ∀ ω∉B,∀ (x : RowVector d) (θ : ℝ),0≤θ → θ≤1 →
      let q := U ω
      let D := score loss (h q) (a q) (u q) (v q) x θ
      let M := ∫ z,D z ∂μ
      0≤M → γ*r≤((Finset.univ.filter fun b ↦ -G*‖x-mix (u q) (v q) θ‖≤
        ∑ i : Fin N with N-k q b ≤ i.val,(D (S ω i)-M)).card:ℝ) := by
  classical
  let f (q : A) (z : Z) : Fin 3 → ℝ := ![0,loss (u q) z-loss (a q) z,loss (v q) z-loss (a q) z]
  let R (q : A) (z : Z) := panelPack (h q z) (f q z)
  let Y (q : A) (z : Z) := R q z-∫ z',R q z' ∂μ
  have hL (w : A → H) (hw : Measurable w) :
      Measurable (fun t : A × Z ↦ loss (w t.1) t.2) := p.joint_measurable.comp ((hw.comp measurable_fst).prodMk measurable_snd)
  have hRm : Measurable (Function.uncurry R) := by
    apply measurable_panelPack hh;intro i
    fin_cases i
    · exact measurable_const
    · exact (hL u hu).sub (hL a ha)
    · exact (hL v hv).sub (hL a ha)
  have hRB (q : A) : ∃ B : ℝ,∀ z,‖R q z‖≤B := by
    let b : Fin 3 → ℝ := ![0,G*‖(u q:RowVector d)-a q‖,G*‖(v q:RowVector d)-a q‖]
    have hf (i : Fin 3) (z : Z) : ‖f q z i‖≤b i := by
      fin_cases i
      · simp [f,b]
      · exact p.sample_lipschitz _ (u q).2 _ (a q).2 z
      · exact p.sample_lipschitz _ (v q).2 _ (a q).2 z
    refine ⟨Real.sqrt ((∑ _ : Fin d,G^2)+∑ i,(b i)^2),fun z ↦ ?_⟩
    rw [PiLp.norm_eq_of_L2];apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_add];apply add_le_add <;> apply Finset.sum_le_sum <;> intro i _
    · simp only [R,panelPack,WithLp.ofLp_toLp,Fin.append_left]
      exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (h q z) i).trans (hb q z)) 2
    · simp only [R,panelPack,WithLp.ofLp_toLp,Fin.append_right]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf i z) 2
  have hRi (q : A) : Integrable (R q) μ := by
    obtain ⟨b,hb'⟩ := hRB q
    exact Integrable.of_bound (hRm.comp measurable_prodMk_left).aestronglyMeasurable b (.of_forall hb')
  have hY : Measurable (Function.uncurry Y) :=
    hRm.sub (hRm.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
  have hYB (q : A) : ∃ b : ℝ,∀ z,‖Y q z‖≤b := by
    obtain ⟨b,hb'⟩ := hRB q
    exact ⟨b+‖∫ z,R q z ∂μ‖,fun z ↦ (norm_sub_le _ _).trans (add_le_add_left (hb' z) _)⟩
  have hzero (q : A) : (∫ z,Y q z ∂μ)=0 := by
    rw [show (∫ z,Y q z ∂μ)=_ from integral_sub (hRi q) (integrable_const (∫ z,R q z ∂μ))];simp
  let B := {ω | (U ω,S ω)∈panelSignFailure μ Y k N (γ*r)}
  refine ⟨B,((hU.mono hm le_rfl).prodMk hS) (measurableSet_panelSignFailure hY hYB hk N _),
    condExp_panelSignFailure hm hsg hY hYB hzero hk hU hS hind hlaw hd hr,?_⟩
  intro ω hω x θ h0 h1 q D M hM
  let v' := direction (a q) x θ
  have hpair (z : Z) : ⟪v',R q z⟫=D z := by
    change ⟪panelPack (x-(a q:RowVector d)) ![1,-θ,-(1-θ)],panelPack (h q z) (f q z)⟫=D z
    rw [panelPack_inner,
      real_inner_comm (h q z) (x-(a q:RowVector d))]
    simp [f,Fin.sum_univ_three,D,score];ring
  have he (z : Z) : ⟪v',Y q z⟫=D z-M := by
    change ⟪v',R q z-∫ z,R q z ∂μ⟫=_
    have hm' : ∫ z,⟪v',R q z⟫ ∂μ=⟪v',∫ z,R q z ∂μ⟫ := (innerSL ℝ v').integral_comp_comm (hRi q)
    rw [inner_sub_right,←hm'];simp only [hpair];rfl
  obtain ⟨b,hb'⟩ := hYB q
  have cap : scoreCap μ (Y q) v'≤G*‖x-mix (u q) (v q) θ‖ := by
    apply (scoreCap_iff_ae_le hb' _ _).mpr
    apply Filter.Eventually.of_forall;intro z
    have ⟨hleft,hright⟩ := centered_chord_cap μ (h q) (u q).2 (v q).2 (hs q) (hb q) x h0 h1 hM z
    exact (he z).le.trans (hleft.trans hright)
  let sums (i : Fin r) := suffixValue (fun j z ↦ Y q (z j)) (k q i) (S ω)
  have hcount : γ*r≤weakPassCount sums v' (scoreCap μ (Y q) v') := le_of_not_gt fun he ↦ hω ⟨v',he⟩
  rw [weakPassCount_eq_card] at hcount
  apply hcount.trans;apply Nat.cast_le.mpr;apply Finset.card_le_card
  intro b hgood
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hz := (neg_le_neg cap).trans (Finset.mem_filter.mp hgood).2
  simpa only [sums,suffixValue,inner_sum,he,neg_mul] using hz

end LastIterate.Illustrations
