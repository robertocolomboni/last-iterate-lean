module
public import LastIterate.Scalar.UpperMean
public import LastIterate.Scalar.Reflection
public import Mathlib.Probability.Independence.Integration

/-! The scalar envelope proposition for the actual last iterate. Its update
need not be proximal or be determined by the most recent observation. -/
@[expose] public section
namespace LastIterate.Scalar
open Set MeasureTheory ProbabilityTheory
variable {a b η : ℝ} {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {loss : ℝ → Z → ℝ} {L : Z → ℝ}

namespace MomentLoss
variable (l : MomentLoss a b μ loss L)
include l

omit [IsProbabilityMeasure μ] in
theorem path_le (p top : Ivl a b) (htop : ∀ x,x≤top) (n : ℕ)
    (W : Fin (n+1) → Ivl a b) (z : Fin n → Z)
    (hs : ∀ i : Fin n, Allowed η (η*L (z i)) (slice (l.lip (z i)).continuousOn) (W i.castSucc) (W i.succ)) :
    W (Fin.last n) ≤ Chain.run (l.map η p) n top z := by
  induction n with
  | zero => exact htop _
  | succ n ih =>
    have h := ih (fun i ↦ W i.castSucc) (fun i ↦ z i.castSucc) (fun i ↦ hs i.castSucc)
    exact l.dominates η p _ _ _ _ h (hs (Fin.last n))

theorem one_side (hη : 0<η) {p : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    {top : Ivl a b} (htop : ∀ x, x≤top) {n : ℕ} (hn : 0<n)
    (W : Fin (n+1) → Ω → Ivl a b) (hm : Measurable (W (Fin.last n))) (Y : Ω → Fin n → Z)
    (hY : MeasurePreserving Y P (Chain.law μ n))
    (hs : ∀ᵐ ω ∂P, ∀ i : Fin n, Allowed η (η*L (Y ω i)) (slice (l.lip (Y ω i)).continuousOn)
      (W i.castSucc ω) (W i.succ ω)) :
    (∫ ω,rightGap μ loss p (W (Fin.last n) ω) ∂P) ≤
      energy p top/(2*n*η) + (5/2)*η*(∫ z,L z^2 ∂μ) := by
  let f := Chain.run (l.map η p) n top
  have hf : Measurable f := (Chain.run_meas (l.map_measurable η p) n).comp (measurable_const.prodMk measurable_id)
  let g := rightGap μ loss p
  have hg : Measurable g := (l.continuous_gap p).measurable
  obtain ⟨C,hC⟩ := compact_bound (l.continuous_gap p)
  have h := integral_mono_ae (test_int hm hg hC) (test_int (hf.comp hY.measurable) hg hC) (hs.mono fun ω hw ↦
    l.monotone_gap hp (l.path_le p top htop n (fun i ↦ W i ω) (Y ω) hw))
  have he : (∫ ω,g (f (Y ω)) ∂P) = Chain.mean μ (l.map η p) g n top := by
    change _ = ∫ z,g (f z) ∂Chain.law μ n
    rw [← hY.map_eq]
    exact (integral_map (μ:=P) hY.measurable.aemeasurable (hg.comp hf).aestronglyMeasurable).symm
  exact (h.trans_eq he).trans (l.upper_mean hη hp htop hn)

/-- Proposition scalar-envelope: a bounded interval, true iid samples, a
finite second moment, and the common all-comparator step. Adaptedness can
be omitted: domination of the learner is pathwise. -/
theorem scalar_envelope (hη : 0<η) {p : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    {n : ℕ} (hn : 0<n) (W : Fin (n+1) → Ω → Ivl a b) (hw : Measurable (W (Fin.last n)))
    (Y : Fin n → Ω → Z) (hm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i,P.map (Y i)=μ)
    (hstep : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ u : Ivl a b,
      2*η*(loss (W i.castSucc ω) (Y i ω)-loss u (Y i ω)) ≤
        ((W i.castSucc ω:ℝ)-u)^2-((W i.succ ω:ℝ)-u)^2+η^2*L (Y i ω)^2) :
    (∫ ω, excessRisk (Icc a b) μ loss (W (Fin.last n) ω) ∂P) ≤
      ((b-(p:ℝ))^2+((p:ℝ)-a)^2)/(2*n*η)+5*η*(∫ z,L z^2 ∂μ) := by
  let X (ω : Ω) := fun i ↦ Y i ω
  have hX : MeasurePreserving X P (Chain.law μ n) := ⟨Measurable.of_eval hm,by
    simpa only [X,Chain.law,hlaw] using hind.map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)⟩
  have hs : ∀ᵐ ω ∂P, ∀ i, Allowed η (η*L (X ω i)) (slice (l.lip (X ω i)).continuousOn) (W i.castSucc ω) (W i.succ ω) :=
    hstep.mono fun ω h i u ↦ by
      change _ ≤ _-_+(η*L (Y i ω))^2
      rw [mul_pow]; exact h i u
  let top : Ivl a b := ⟨b,p.2.1.trans p.2.2,le_rfl⟩
  let negtop : Ivl (-b) (-a) := ⟨-a,neg_le_neg (p.2.1.trans p.2.2),le_rfl⟩
  have h₁ := l.one_side hη hp (top:=top) (fun x ↦ x.2.2) hn W hw X hX hs
  have h₂ := l.reflected.one_side hη (mirror_min hp) (top:=negtop) (fun x ↦ x.2.2) hn
    (fun i ω ↦ flip (W i ω)) (flip_meas.comp hw) X hX
    (hs.mono fun ω h i ↦ l.mirror_allowed _ _ _ (h i))
  let g := rightGap μ loss p
  let g' := rightGap μ (mirror loss) (flip p)
  have hsplit (w : Ivl a b) : excessRisk (Icc a b) μ loss w = g w+g' (flip w) := by
    rw [excessRisk,optimalRisk_eq_of_min p.2 hp]
    change _ = (populationRisk μ loss (max p w : Ivl a b)-_) + (populationRisk μ (mirror loss) (max (flip p) (flip w) : Ivl (-b) (-a)) - _)
    rcases le_total p w with h|h
    · rw [max_eq_right h,max_eq_left (show flip w≤flip p from neg_le_neg (show (p:ℝ) ≤ (w:ℝ) from h))]
      simp only [mirror_risk,flip,neg_neg,sub_self,add_zero]
    · rw [max_eq_left h,max_eq_right (show flip p≤flip w from neg_le_neg (show (w:ℝ) ≤ (p:ℝ) from h))]
      simp only [mirror_risk,flip,neg_neg,sub_self,zero_add]
  obtain ⟨C,hC⟩ := compact_bound (l.continuous_gap p)
  obtain ⟨D,hD⟩ := compact_bound (l.reflected.continuous_gap (flip p))
  simp_rw [hsplit]
  have hgi : Integrable (fun ω ↦ g (W (Fin.last n) ω)) P := test_int hw (l.continuous_gap p).measurable hC
  have hgj : Integrable (fun ω ↦ g' (flip (W (Fin.last n) ω))) P :=
    test_int (flip_meas.comp hw) (l.reflected.continuous_gap (flip p)).measurable hD
  rw [integral_add hgi hgj]
  refine (add_le_add h₁ h₂).trans_eq ?_
  dsimp [energy,top,negtop,flip]
  ring

end MomentLoss
end LastIterate.Scalar
