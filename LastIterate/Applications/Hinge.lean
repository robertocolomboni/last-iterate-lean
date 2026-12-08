module
public import LastIterate.Applications.Truncated
public import LastIterate.Applications.Classical
public import LastIterate.Lower.HingeMinimax
import all LastIterate.Lower.HingeExperiment
import all LastIterate.Lower.HingeMinimax
import all LastIterate.Lower.WorstCase
/-! Hinge-loss projected subgradient and exact proximal/PA-I step on
the actual constrained sample problem. -/
@[expose] public section
namespace LastIterate.Applications
open Set Real MeasureTheory WorstCase HingeExperiment ClassicalSteps
open scoped RealInnerProductSpace
variable {d n : ℕ} {G D η : ℝ} {H : Set (Ambient d)}
noncomputable def feature (z : Datum d G) := sign z.2 • (z.1:Ambient d)
noncomputable def hingeSlope (x : Ambient d) (z : Datum d G) :=
  if ⟪x,feature z⟫<1 then -(feature z) else 0
theorem feature_norm (z : Datum d G) : ‖feature z‖=‖(z.1:Ambient d)‖ := by
  rw [feature,norm_smul,Real.norm_eq_abs];cases z.2 <;> norm_num [sign]
theorem hinge_eq (x : Ambient d) (z : Datum d G) :
    hinge x z=max (1-⟪x,feature z⟫) 0 := by rw [hinge,feature,real_inner_smul_right]
theorem hinge_plane (x v : Ambient d) (z : Datum d G) (ha : ⟪x,feature z⟫<1) :
    plane (fun w ↦ hinge w z) x (-(feature z)) v=1-⟪v,feature z⟫ := by
  rw [plane,hinge_eq,max_eq_left (by linarith),inner_neg_left,inner_sub_right,
    real_inner_comm (feature z) v,real_inner_comm (feature z) x];ring
theorem hinge_support (x : Ambient d) (z : Datum d G) :
    ‖hingeSlope x z‖≤G ∧ RelativeSupport H (fun v ↦ hinge v z) x (hingeSlope x z) := by
  have hg : ‖feature z‖≤G := by rw [feature_norm];simpa only [Metric.mem_closedBall,dist_zero_right] using z.1.2
  by_cases ha : ⟪x,feature z⟫<1
  · simp only [hingeSlope,ha,↓reduceIte,norm_neg];refine ⟨hg,?_⟩; intro v _
    change plane (fun q ↦ hinge q z) x (-(feature z)) v≤hinge v z
    rw [hinge_plane x v z ha,hinge_eq];exact le_max_left ..
  · simp only [hingeSlope,ha,↓reduceIte,norm_zero]
    refine ⟨(norm_nonneg _).trans hg,?_⟩;intro v _
    change hinge x z+⟪(0:Ambient d),v-x⟫≤hinge v z
    rw [hinge_eq,hinge_eq,max_eq_right (by linarith : 1-⟪x,feature z⟫≤0)]
    simp

theorem hingeSlope_measurable : Measurable (fun q : Ambient d × Datum d G ↦ hingeSlope q.1 q.2) := by
  have hm : Measurable (feature (d:=d) (G:=G)) :=
    ((measurable_of_finite sign).comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst)
  have hi : Continuous (fun q : Ambient d × Ambient d ↦ ⟪q.1,q.2⟫) := continuous_fst.inner continuous_snd
  exact (hm.comp measurable_snd).neg.ite
    (measurableSet_lt (hi.measurable.comp (measurable_fst.prodMk (hm.comp measurable_snd))) measurable_const) measurable_const

theorem hinge_prox (x : Ambient d) (z : Datum d G) (hx : x∈H) (hη : 0<η) :
    let k := min η (hinge x z/‖(z.1:Ambient d)‖^2)
    let y := x+k•feature z
    y∈H → IsExactProx H (fun v ↦ hinge v z) η x y := by
  intro k y hy
  by_cases hg : feature z=0
  · have hye : y=x := by simp [y,hg]
    rw [hye];refine ⟨hx,isMinOn_iff.mpr ?_⟩;intro v _
    simpa [hinge_eq,hg] using (le_add_of_nonneg_right (a:=(1:ℝ)) (by positivity : 0≤‖v-x‖^2/(2*η)))
  by_cases ha : ⟪x,feature z⟫<1
  · have ht : trunc (fun w ↦ hinge w z) x (-(feature z)) 0=(fun w ↦ hinge w z) := by
      funext v;rw [trunc,hinge_plane x v z ha,hinge_eq]
    have hi : x-min η ((hinge x z-0)/‖-feature z‖^2)•(-feature z)=y := by
      simp [y,k,sub_neg_eq_add,feature_norm]
    have hh := truncated_feasible (f:=fun w ↦ hinge w z) (c:=0) hη (le_max_right ..) (neg_ne_zero.mpr hg)
      (hi.symm ▸ hy)
    rwa [ht,hi] at hh
  · have he : hinge x z=0 := by rw [hinge_eq,max_eq_right (by linarith)]
    have hye : y=x := by simp [y,k,he,min_eq_right hη.le]
    rw [hye];refine ⟨hx,isMinOn_iff.mpr ?_⟩; intro v _
    have hn : 0≤hinge v z := le_max_right ..
    simpa only [he,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero] using
      (add_nonneg hn (by positivity : 0≤‖v-x‖^2/(2*η)))

theorem hinge_population_rates (hd : 0<d) :
    ∃ K : ℝ,0<K ∧
    (∀ {n : ℕ} {D G : ℝ} {b : Bool} (hn : 0<n) (_ : 0<D) (_ : 0<G),
      let η := D/(G*sqrt n)
      ∀ (A : Learner d n D G η) (_ : ClassicalRun (D:=D) (G:=G) (η:=η) b hn A)
        (I : Task d D G),mean (η:=η) A I.fullInstance≤K*(D*G/sqrt n)) ∧
    (∀ {n : ℕ} {D G δ : ℝ} {b : Bool} (hn : 0<n) (_ : 0<D) (_ : 0<G) (_ : 0<δ) (_ : δ<1),
      let η := D/(G*sqrt (n*log (exp 1/δ)))
      ∀ (A : Learner d n D G η) (_ : ClassicalRun (D:=D) (G:=G) (η:=η) b hn A)
        (I : Task d D G),1-δ≤(experiment (η:=η) A I.fullInstance).real
          {w | excessRisk I.H I.ν hinge ((A I.fullInstance.publicProblem).path n w)≤
            K*(D*G*min 1 (sqrt (log (exp 1/δ)/n)))}) := by
  obtain ⟨K,hK,h⟩ := classical_methods hd
  refine ⟨K,hK,?_,?_⟩
  · intro n D G b hn hD hG η A hr I
    exact h.2.1 hn hD hG A hr I.fullInstance
  · intro n D G δ b hn hD hG hδ hδ' η A hr I
    exact h.2.2.1 hn hD hG hδ hδ' A hr I.fullInstance

theorem hinge_matching_lower (hd : 0<d) (hn : 0<n) (hD : 0<D) (hG : 0<G)
    (hregime : D*G≤2 ∨ 2≤d) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8) :
    ENNReal.ofReal (D*G/(64*sqrt n)) ≤ minimaxMean d n D G ∧
      ENNReal.ofReal (D*G*min 1 (sqrt (log (exp 1/δ)/n))/16) ≤ minimaxQuant d n D G δ := by
  rcases hregime with hg | hd'
  · exact sharp_hinge_interval hd hn hD hG hg hδ hδ'
  obtain ⟨hm,hp⟩ := sharp_hinge_plane hd' hn hD hG hδ hδ'
  have hsq : sqrt 2≤2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hbase : D*G/2≤D*(G/sqrt 2) := by
    rw [mul_div_assoc];apply mul_le_mul_of_nonneg_left _ hD.le
    exact div_le_div_of_nonneg_left hG.le (by positivity) hsq
  have hr : 0≤min 1 (sqrt (log (exp 1/δ)/n)) := le_min zero_le_one (sqrt_nonneg _)
  constructor
  · apply le_trans (ENNReal.ofReal_le_ofReal ?_) hm
    rw [show D*G/(64*sqrt n)=D*G/2/(32*sqrt n) by ring]
    exact div_le_div_of_nonneg_right hbase (by positivity)
  · apply le_trans (ENNReal.ofReal_le_ofReal ?_) hp
    linarith only [mul_le_mul_of_nonneg_right hbase hr]
end LastIterate.Applications
