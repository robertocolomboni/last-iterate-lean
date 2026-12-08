module
public import LastIterate.Scalar.Calibration
public import LastIterate.Scalar.Restart

/-! Confidence bound for the actual scalar learner. Uniform slope bound
is used here, in addition to the assumptions of the mean proposition. -/
@[expose] public section
namespace LastIterate.Scalar
open MeasureTheory Set
open Real (log exp)
variable {a b η G : ℝ} {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {loss : ℝ → Z → ℝ} {L : Z → ℝ}

omit [IsProbabilityMeasure μ] in
theorem clamped_alternative {p : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p) (x : Ivl a b) :
    excessRisk (Icc a b) μ loss x = rightGap μ loss p x ∨
    excessRisk (Icc a b) μ loss x = rightGap μ (mirror loss) (flip p) (flip x) := by
  rw [excessRisk,optimalRisk_eq_of_min p.2 hp]
  rcases le_total p x with h|h
  · left; rw [rightGap,max_eq_right h]
  · right; rw [rightGap,max_eq_right (show flip p≤flip x from neg_le_neg (show (x:ℝ)≤(p:ℝ) from h))]
    simp only [mirror_risk,flip,neg_neg]

namespace MomentLoss
variable (l : MomentLoss a b μ loss L)
include l

theorem scalar_envelope_pac (hη : 0<η) {p : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    (hb : ∀ z,L z≤G) {n : ℕ} (hn : 0<n) (W : Fin (n+1) → Ω → Ivl a b) (hw : Measurable (W (Fin.last n)))
    (Y : Fin n → Ω → Z) (hm : ∀ i, Measurable (Y i)) (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i,P.map (Y i)=μ)
    (hstep : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ u : Ivl a b, 2*η*(loss (W i.castSucc ω) (Y i ω)-loss u (Y i ω)) ≤
        ((W i.castSucc ω:ℝ)-u)^2-((W i.succ ω:ℝ)-u)^2+η^2*L (Y i ω)^2)
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    1-δ ≤ P.real {ω | excessRisk (Icc a b) μ loss (W (Fin.last n) ω) ≤
      36*min ((b-a)*G) ((b-a)^2/(n*η)+η*G^2*log (exp 1/δ))} := by
  let B := b-a
  let D := B^2/(n*η)+η*G^2*log (exp 1/δ)
  let E (ω : Ω) := excessRisk (Icc a b) μ loss (W (Fin.last n) ω)
  let good := {ω | E ω≤36*min (B*G) D}
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hG : 0≤G := (integral_nonneg l.nonneg).trans ((integral_mono l.integral_lip (integrable_const G) hb).trans_eq (by simp))
  have hB : 0≤B := sub_nonneg.mpr (p.2.1.trans p.2.2)
  have hD : 0≤D := by
    have hlog : 0≤log (exp 1/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith only [hδ1,Real.add_one_le_exp (1:ℝ)]))
    dsimp [D]; positivity
  have hcap (x : Ivl a b) : excessRisk (Icc a b) μ loss x ≤ B*G := by
    rw [excessRisk,optimalRisk_eq_of_min p.2 hp]
    calc _ ≤ _ := (le_abs_self _).trans ((l.uniform hb).abs_risk_sub_le x.2 p.2)
         _ ≤ B*G := by
           rw [Real.norm_eq_abs,mul_comm]
           exact mul_le_mul_of_nonneg_right (abs_le.mpr
             ⟨by dsimp [B];linarith [x.2.1,p.2.2],by dsimp [B];linarith [x.2.2,p.2.1]⟩) hG
  change 1-δ ≤ P.real good
  by_cases hzero : B*G=0
  · have he : good=univ := eq_univ_of_forall (fun ω ↦ by
        change E ω≤36*min (B*G) D; rw [hzero,min_eq_left hD,mul_zero]
        exact (hcap _).trans_eq hzero)
    rw [he,probReal_univ]; linarith
  have hB' : 0<B := lt_of_le_of_ne hB (fun hh ↦ hzero (by rw [← hh,zero_mul]))
  have hG' : 0<G := lt_of_le_of_ne hG (fun hh ↦ hzero (by rw [← hh,mul_zero]))
  obtain ⟨r,k,hr,hprob,hcal⟩ := scalar_calibration hB' hG' hη hN hδ hδ1
  let X (ω : Ω) := fun i ↦ Y i ω
  have hX : MeasurePreserving X P (Chain.law μ n) := ⟨Measurable.of_eval hm,by
    simpa only [X,Chain.law,hlaw] using hind.map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)⟩
  have hs : ∀ᵐ ω ∂P, ∀ i, Allowed η (η*L (X ω i)) (slice (l.lip (X ω i)).continuousOn) (W i.castSucc ω) (W i.succ ω) :=
    hstep.mono fun ω h i u ↦ by change _ ≤ _-_+(η*L (Y i ω))^2; rw [mul_pow]; exact h i u
  let top : Ivl a b := ⟨b,p.2.1.trans p.2.2,le_rfl⟩
  let negtop : Ivl (-b) (-a) := ⟨-a,neg_le_neg (p.2.1.trans p.2.2),le_rfl⟩
  have hBneg : -a- -b=B := by dsimp [B]; ring
  have h₁ := l.learner_upper_tail hp hη hG' hb hB' hn (top:=top) (fun x ↦ x.2.2) hr k W X hX hs
  have h₂ := l.reflected.learner_upper_tail (mirror_min hp) hη hG' hb (hBneg.symm ▸ hB') hn
    (top:=negtop) (fun x ↦ x.2.2) hr k (fun i ω ↦ flip (W i ω)) X hX
    (hs.mono fun ω h i ↦ l.mirror_allowed _ _ _ (h i))
  rw [hBneg] at h₂
  let H := B^2/(2*n*η)+(5/2)*η*G^2+r/n+6*k*(η*G^2)
  let A := {ω | H ≤ rightGap μ loss p (W (Fin.last n) ω)}
  let A' := {ω | H ≤ rightGap μ (mirror loss) (flip p) (flip (W (Fin.last n) ω))}
  have hbad : goodᶜ ⊆ A ∪ A' := by
    intro ω hω
    have hfail : 36*min (B*G) D < E ω := lt_of_not_ge hω
    have hdc : E ω ≤ 36*(B*G) := by linarith only [hcap (W (Fin.last n) ω),mul_nonneg hB hG]
    have hterm : H≤E ω := by
      by_cases hh : B*G≤D
      · rw [min_eq_left hh] at hfail; linarith only [hdc,hfail]
      · rw [min_eq_right (le_of_not_ge hh)] at hfail; exact hcal.trans hfail.le
    rcases clamped_alternative hp (W (Fin.last n) ω) with h|h
    · exact Or.inl (hterm.trans_eq h)
    · exact Or.inr (hterm.trans_eq h)
  have hmeasure := (measureReal_mono (μ:=P) hbad).trans ((measureReal_union_le A A').trans (add_le_add (h₁.trans hprob) (h₂.trans hprob)))
  have he : Measurable E := ((l.uniform hb).measurable_feasible_excess hG).comp hw
  rw [probReal_compl_eq_one_sub (measurableSet_le he measurable_const)] at hmeasure
  linarith only [hmeasure]

end MomentLoss
end LastIterate.Scalar
