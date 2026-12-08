module
public import LastIterate.Illustrations.TwoPoint

/-! A single good set on the original sample space works for all pairs, even pairs
selected using the entire trajectory. Only integrability of raw losses is used. -/
public section
namespace LastIterate.Illustrations
open MeasureTheory ProbabilityTheory Set LastIterate.Signs LastIterate.Panel
open scoped RealInnerProductSpace BigOperators
universe u v

/-- The constants do not depend on the anchors, the source law, the dimensions or the sample size. -/
theorem two_point_suffix_signs :
    ∃ c C γ : ℝ, ∃ Q : ℕ,0<c ∧ 0<C ∧ 0<γ ∧ 8≤Q ∧
    ∀ {d N r : ℕ} {Ω : Type u} {Z : Type v} [MeasurableSpace Ω] [MeasurableSpace Z]
      {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
      {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {G : ℝ}
      (_ : PopulationLossOn H μ loss G) (a u v : H) (h : Z → RowVector d)
      (_ : Measurable h) (_ : ∀ z,‖h z‖≤G) (_ : ∀ z,RelativeSupport H (fun y ↦ loss y z) a (h z))
      (S : Fin N → Ω → Z) (_ : iIndepFun S P) (_ : ∀ i,HasLaw (S i) μ P)
      (k : Fin r → ℕ) {t : ℝ} (_ : 1≤t) (_ : GeometricSchedule Q t k) (_ : ∀ i,k i≤N)
      (_ : C*((d+3:ℕ)+1:ℝ)≤r),
    ∃ B : Set Ω,MeasurableSet B ∧ P.real B≤Real.exp (-c*r) ∧
      ∀ ω∉B,∀ (x : RowVector d) (θ : ℝ),0≤θ → θ≤1 →
      let D := score loss h a u v x θ
      let m := ∫ z,D z ∂μ
      0≤m → γ*r≤((Finset.univ.filter fun b ↦ -G*‖x-mix u v θ‖≤
        ∑ i : Fin N with N-k b ≤ i.val,(D (S i ω)-m)).card:ℝ) := by
  obtain ⟨c,C,γ,Q,hc,hC,hγ,hQ,hs⟩ := sign_theorem_complete.{u}
  refine ⟨c,C,γ,Q,hc,hC,hγ,hQ,?_⟩
  intro d N r Ω Z mΩ mZ P hP μ hμ H loss G p a u v h hh hb hsup S hind hlaw k t ht hk hN hr
  let A := packet loss h a u v
  have ⟨hAm,hAi⟩ := packet_properties p a u v hh hb
  let Y (z : Z) := A z-∫ z',A z' ∂μ
  have hYm : Measurable Y := hAm.sub measurable_const
  have hYi : Integrable Y μ := hAi.sub (integrable_const _)
  have hAi' : Integrable A μ := hAi
  have hY0 : (∫ z,Y z ∂μ)=0 := by rw [show (∫ z,Y z ∂μ)=_ from integral_sub hAi' (integrable_const (∫ z,A z ∂μ))];simp
  let ν := μ.map Y
  have hp : MeasurePreserving Y μ ν := ⟨hYm,rfl⟩
  let : IsProbabilityMeasure ν := hp.hasLaw.isProbabilityMeasure_iff.mp inferInstance
  let X (i : Fin N) (ω : Ω) := Y (S i ω)
  have hI : iIndepFun X P := hind.comp (fun _ ↦ Y) (fun _ ↦ hYm)
  have hL (i : Fin N) : HasLaw (X i) ν P := hp.comp_hasLaw (hlaw i)
  have hi : Integrable id ν := (hp.integrable_comp aestronglyMeasurable_id).mp hYi
  obtain ⟨B,hB,hprob,hgood⟩ := hs.reversedSuffixes hI hL hi (hp.hasLaw.integral_eq.symm.trans hY0) ht k hk hN hr
  refine ⟨B,hB,hprob,?_⟩
  intro ω hω x θ hθ hθ' D m hm
  let v' := direction a x θ
  have hmean : (∫ z,⟪v',A z⟫ ∂μ)=⟪v',∫ z,A z ∂μ⟫ := (innerSL ℝ v').integral_comp_comm hAi
  have he (z : Z) : ⟪v',Y z⟫=D z-m := by
    change ⟪v',A z-∫ z,A z ∂μ⟫=_
    rw [inner_sub_right,←hmean]
    simp only [A,v',packet_pair];rfl
  have cap : projectionEssSup ν v'≤(G*‖x-mix u v θ‖:ℝ) := by
    apply essSup_le_of_ae_le _
    apply (ae_map_iff hYm.aemeasurable (measurableSet_le (measurable_coe_real_ereal.comp
      (innerSL ℝ v').continuous.measurable) measurable_const)).mpr
    apply Filter.Eventually.of_forall;intro z
    obtain ⟨h₁,h₂⟩ := centered_chord_cap μ h u.2 v.2 hsup hb x hθ hθ' hm z
    exact EReal.coe_le_coe_iff.mpr ((he z).le.trans (h₁.trans h₂))
  have hbound := (hgood ω hω v' (cap.trans_lt (EReal.coe_lt_top _))).trans
    (weakPassCount_ge_signDateCount _ v' cap)
  rw [weakPassCount_eq_card] at hbound
  have hsum (b : Fin r) : ⟪v',suffixValue X (k b) ω⟫=
      ∑ i : Fin N with N-k b ≤ i.val,(D (S i ω)-m) := by
    simp only [suffixValue,inner_sum,X,he]
  simpa only [hsum,neg_mul] using hbound

end LastIterate.Illustrations
