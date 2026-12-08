module
public import LastIterate.Exact.IIDSwap

/-! The expected generalization gap. Integrability of raw test/training
losses comes from the single original sample anchor and deterministic
motion, not a uniform bound on sample loss values. -/
@[expose] public section
namespace LastIterate.Exact
open Set MeasureTheory Scalar.Chain Finset
open scoped BigOperators
noncomputable section

/-- The same exchange argument works for a full ordered sample, or at a
fixed prefix for two scalar updates. The swap preserves the *actual*
joint sampling law; it need not preserve the ordered training output. -/
theorem independent_copy_exchange {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {S : Ω × Z → Ω × Z} (hs : MeasurePreserving S (P.prod μ) (P.prod μ))
    {F : Ω × Z → ℝ} {D : Ω → ℝ} (hF : Integrable F (P.prod μ)) (hf : Measurable F) (hD : Integrable D P) :
    (∫ w,(∫ z,F (w,z) ∂μ)-D w ∂P)=∫ q,F (S q)-D q.1 ∂P.prod μ := by
  have hF' : Integrable (fun q ↦ F (S q)) (P.prod μ) := hs.integrable_comp_of_integrable hF
  rw [integral_sub hF.integral_prod_left hD,← integral_prod _ hF,integral_sub hF' (hD.comp_fst μ),
    integral_fun_fst,probReal_univ,one_smul]
  congr 1
  calc
    _ = ∫ q,F q ∂(P.prod μ).map S := by rw [hs.map_eq]
    _ = _ := integral_map hs.measurable.aemeasurable hf.aestronglyMeasurable

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E}
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {G η : ℝ} {n : ℕ}
namespace EnvelopeData
variable (P : EnvelopeData H μ loss G) (hη : 0<η)

include P in
omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem loss_integrable_moving {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω} [IsProbabilityMeasure M]
    {Y : Ω → H} (hY : Measurable Y) {a : Ω → Z} (ha : MeasurePreserving a M μ) (w : H)
    {B : ℝ} (hb : ∀ q,‖(Y q:E)-w‖≤B) : Integrable (fun q ↦ loss (Y q) (a q)) M := by
  have hi := ha.integrable_comp_of_integrable (P.data.integrable w.2)
  apply (hi.norm.add (integrable_const (G*B))).mono' (P.data.joint_measurable.comp (hY.prodMk ha.measurable)).aestronglyMeasurable
  refine .of_forall fun q ↦ ?_
  change |loss (Y q) (a q)|≤|loss w (a q)|+G*B
  have hh := (P.data.sample_lipschitz _ (Y q).2 _ w.2 (a q)).trans (mul_le_mul_of_nonneg_left (hb q) P.bound_nonneg)
  have hv := abs_sub_le (loss (Y q) (a q)) (loss w (a q)) 0
  simp only [sub_zero] at hv
  linarith only [hv,hh]

def training (w : H) (z : Fin n → Z) := (∑ i : Fin n,loss (P.walk hη w z n) (z i))/(n:ℝ)
def replaceCost (w : H) (i : Fin n) (q : (Fin n → Z) × Z) :=
  loss (P.walk hη w (Function.update q.1 i q.2) n) (q.1 i)-loss (P.walk hη w q.1 n) (q.1 i)

theorem expected_exchange (w : H) (hn : 0<n) :
    (∫ z,populationRisk μ loss (P.walk hη w z n)-P.training hη w z ∂law μ n)=
      (∑ i : Fin n,∫ q,P.replaceCost hη w i q ∂(law μ n).prod μ)/(n:ℝ) ∧
    |∫ z,populationRisk μ loss (P.walk hη w z n)-P.training hη w z ∂law μ n|≤2*η*G^2 := by
  let ν := law μ n
  let N := ν.prod μ
  let Y (z : Fin n → Z) := P.walk hη w z n
  let F (q : (Fin n → Z) × Z) := loss (Y q.1) q.2
  let A (z : Fin n → Z) := populationRisk μ loss (Y z)
  let D (i : Fin n) (z : Fin n → Z) := loss (Y z) (z i)
  have hF : Integrable F N := P.loss_integrable_moving ((P.walk_measurable hη w n).comp measurable_fst)
    (measurePreserving_snd (μ:=ν) (ν:=μ)) w (fun q ↦ P.walk_radius hη w q.1 n)
  have hmF : Measurable F := P.data.joint_measurable.comp (((P.walk_measurable hη w n).comp measurable_fst).prodMk measurable_snd)
  have hA : Integrable A ν := hF.integral_prod_left
  have hD (i : Fin n) : Integrable (D i) ν := P.loss_integrable_moving (P.walk_measurable hη w n)
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i) w (fun z ↦ P.walk_radius hη w z n)
  have hi (i : Fin n) : (∫ z,A z-D i z ∂ν)=∫ q,P.replaceCost hη w i q ∂N :=
    independent_copy_exchange (swapSample_law μ i) hF hmF (hD i)
  have hrep (i : Fin n) : Integrable (P.replaceCost hη w i) N :=
    ((swapSample_law μ i).integrable_comp_of_integrable hF).sub ((hD i).comp_fst μ)
  have hbound (i : Fin n) (q : (Fin n → Z) × Z) : |P.replaceCost hη w i q|≤2*η*G^2 :=
    (P.coupling hη w (Function.update q.1 i q.2) q.1 i (fun j hj ↦ Function.update_of_ne hj _ _)).2.2.2.2 (q.1 i)
  have hcost (i : Fin n) : |∫ q,P.replaceCost hη w i q ∂N|≤2*η*G^2 := by
    exact abs_integral_le_integral_abs.trans (by simpa using integral_mono (hrep i).abs (integrable_const _) (hbound i))
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : (∫ z,A z-P.training hη w z ∂ν)=(∑ i : Fin n,∫ q,P.replaceCost hη w i q ∂N)/(n:ℝ) := by
    simp_rw [← hi]
    have hid (i : Fin n) : Integrable (fun z ↦ A z-D i z) ν := hA.sub (hD i)
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hid i),← integral_div]
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    change A z-(∑ i,D i z)/(n:ℝ)=(∑ i : Fin n,(A z-D i z))/(n:ℝ)
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  refine ⟨he,?_⟩
  change |∫ z,A z-P.training hη w z ∂ν|≤_
  rw [he,abs_div,abs_of_pos (show (0:ℝ)<n by exact_mod_cast hn)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)] using
    sum_le_sum (s:=Finset.univ) (fun i _ ↦ hcost i)
end EnvelopeData

theorem prox_stability (P : EnvelopeData H μ loss G) (hη : 0<η) (hn : 0<n) (w : H) :
    (∀ z z' : Fin n → Z, ∀ i : Fin n, (∀ j≠i,z j=z' j) →
      let e := P.discrepancy hη w z z'
      (∀ t ≤ i.val,e t=0) ∧ ‖e (i.val+1)‖≤2*η*G ∧
      (∀ t,i.val<t → t<n → ‖e (t+1)‖^2+‖e (t+1)-e t‖^2≤‖e t‖^2) ∧
      (‖e n‖^2+∑ t∈Ico (i.val+1) n,‖e (t+1)-e t‖^2≤4*η^2*G^2) ∧
      (∀ a,|loss (P.walk hη w z n) a-loss (P.walk hη w z' n) a|≤2*η*G^2)) ∧
    (∫ z,populationRisk μ loss (P.walk hη w z n)-P.training hη w z ∂law μ n)=
      (∑ i : Fin n,∫ q,P.replaceCost hη w i q ∂(law μ n).prod μ)/(n:ℝ) ∧
    |∫ z,populationRisk μ loss (P.walk hη w z n)-P.training hη w z ∂law μ n|≤2*η*G^2 :=
  ⟨P.coupling hη w,P.expected_exchange hη w hn⟩
end
end LastIterate.Exact
