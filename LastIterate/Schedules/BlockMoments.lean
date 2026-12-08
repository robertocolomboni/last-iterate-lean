module

public import LastIterate.Schedules.Coupling
public import LastIterate.Signs.Win
public import Mathlib.Probability.Moments.Variance
import all LastIterate.Lower.AffineTesting
import all LastIterate.Schedules.Walk
import all LastIterate.Schedules.Coupling

/-! The manuscript's variance bifurcation for a positive-drift weighted
block: Chebyshev at V≤4; fair second/fourth moments and Paley–Zygmund
at V>4, followed by shared-uniform stochastic domination (4281–4291). -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory ProbabilityTheory AffineTesting Signs
open scoped BigOperators ENNReal
variable {n : ℕ}

noncomputable abbrev iid (r : Bias) (n : ℕ) := productLaw (fun _ : Fin n ↦ r)

theorem preimage_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} {f : X → Y} (hf : MeasurePreserving f P Q) {E : Set Y}
    (hE : MeasurableSet E) : P.real (f ⁻¹' E) = Q.real E := by
  rw [measureReal_def,measureReal_def,← Measure.map_apply hf.measurable hE,hf.map_eq]

theorem sign_mean (r : Bias) : (∫ b, sign b ∂signLaw r) = -r.val := by
  rw [integral_fintype Integrable.of_finite,Fintype.sum_bool]
  simp [signLaw,law_atom,weight,AffineTesting.flip,sign,smul_eq_mul]; ring

theorem block_mean (r : Bias) (x : Fin n → ℝ) :
    (∫ z, signedSum x z ∂iid r n) = -r.val * ∑ i, x i := by
  unfold signedSum
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const]
  have hm := measurePreserving_eval (fun _ : Fin n ↦ signLaw r) i
  have he := integral_map (μ:=iid r n) hm.measurable.aemeasurable (f:=sign)
    (measurable_of_finite sign).aestronglyMeasurable
  rw [hm.map_eq,sign_mean] at he
  rw [← he]

theorem finite_memLp {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsFiniteMeasure P] (f : X → ℝ) : MemLp f 2 P :=
  (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr Integrable.of_finite

theorem block_variance (r : Bias) (x : Fin n → ℝ) : variance (signedSum x) (iid r n) ≤ ∑ i, x i^2 := by
  let X (i : Fin n) (b : Bool) := sign b*x i
  have h := variance_sum_pi (μ:=fun _ : Fin n ↦ signLaw r) (X:=X) (fun i ↦ finite_memLp _ _)
  have he : signedSum x = ∑ i, fun z : Fin n → Bool ↦ X i (z i) := by funext z; simp [signedSum,X]
  rw [he,h]
  apply Finset.sum_le_sum
  intro i _
  apply (variance_le_expectation_sq (measurable_of_finite _).aestronglyMeasurable).trans_eq
  have hsq : X i^2 = fun _ : Bool ↦ x i ^ 2 := by funext b; cases b <;> simp [X,sign]
  rw [hsq,integral_const,probReal_univ,one_smul]

theorem fair_expect (f : (Fin n → Bool) → ℝ) : (∫ z, f z ∂iid fair n) = 𝔼 z, f z := by
  rw [integral_fintype Integrable.of_finite,Fintype.expect_eq_sum_div_card]
  have hm (z : Fin n → Bool) : (iid fair n).real {z} = (1/2 : ℝ)^n := by
    rw [show (iid fair n).real {z} = (sample (AffineTesting.flip fair) n).real {z} by rfl,sample_atom]
    have hh (b : Bool) : weight (AffineTesting.flip fair) b = 1/2 := by cases b <;> simp [weight,AffineTesting.flip,fair]
    simp [hh]
  simp only [hm,smul_eq_mul,← Finset.mul_sum,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [one_div,inv_pow,div_eq_inv_mul]

theorem fair_flip (n : ℕ) : MeasurePreserving (fun z : Fin n → Bool ↦ fun i ↦ !(z i)) (iid fair n) (iid fair n) := by
  apply measurePreserving_pi
  intro i
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun b ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have he : (fun z : Bool ↦ !z) ⁻¹' {b} = {!b} := by ext z; cases z <;> cases b <;> simp
  rw [he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (law (AffineTesting.flip fair)).real _ = (law (AffineTesting.flip fair)).real _
  rw [law_atom,law_atom]; cases b <;> simp [weight,AffineTesting.flip,fair]

theorem fair_symm (x : Fin n → ℝ) (t : ℝ) :
    (iid fair n).real {z | signedSum x z ≤ -t} = (iid fair n).real {z | t ≤ signedSum x z} := by
  have he (z : Fin n → Bool) : signedSum x (fun i ↦ !(z i)) = -signedSum x z := by
    simp [signedSum,sign_flip,Finset.sum_neg_distrib]
  have hp := preimage_real (fair_flip n) (E:={z | t ≤ signedSum x z}) (Set.to_countable _).measurableSet
  convert hp using 2
  ext z
  change signedSum x z ≤ -t ↔ t ≤ signedSum x (fun i ↦ !(z i))
  rw [he]; constructor <;> intro h <;> linarith

theorem fair_paley (x : Fin n → ℝ) (hv : 4 < ∑ i, x i^2) :
    (1/6)*(1-1/(4*(∑ i,x i^2)))^2 ≤ (iid fair n).real {z | 1/2 ≤ signedSum x z} := by
  let V := ∑ i, x i^2
  let S := signedSum x
  let P := iid fair n
  have hm : (∫ z, S z^2 ∂P) = V := (fair_expect _).trans (sign_second_moment x)
  have h4 : (∫ z, (S z^2)^2 ∂P) ≤ 3*V^2 := by
    simp_rw [← pow_mul,show 2*2=4 by norm_num]; rw [fair_expect]; exact sign_fourth_moment_le x
  have hV : 0<V := by dsimp [V]; linarith
  have hh := paley_zygmund_bound (P:=P) (Y:=fun z ↦ S z^2) (measurable_of_finite _) Integrable.of_finite
    Integrable.of_finite (by norm_num : (0:ℝ)≤1/4) (by rw [hm]; linarith only [hv] : 1/4 < ∫ z, S z^2 ∂P)
    (by positivity : 0 < 3*V^2) h4
  have hsub : {z | (1/4:ℝ) ≤ S z^2} ⊆ {z | (1/2:ℝ) ≤ S z} ∪ {z | S z ≤ -(1/2)} := by
    intro z hz
    by_contra h
    have hu := not_or.mp h
    have h₁ : S z < 1/2 := lt_of_not_ge hu.1
    have h₂ : -(1/2) < S z := lt_of_not_ge hu.2
    change 1/4 ≤ S z^2 at hz
    nlinarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂),hz]
  have hup := (measureReal_mono (μ:=P) hsub).trans (measureReal_union_le _ _)
  rw [show P.real {z | S z ≤ -(1/2)}=P.real {z | (1/2:ℝ)≤S z} from fair_symm x _] at hup
  rw [hm] at hh
  have ha := hh.trans (mul_le_mul_of_nonneg_left hup (by positivity))
  change (1/6)*(1-1/(4*V))^2 ≤ P.real {z | 1/2 ≤ S z}
  set p := P.real {z | 1/2 ≤ S z}
  field_simp
  nlinarith only [ha]

theorem block_chebyshev (r : Bias) (x : Fin n → ℝ) (hmean : 5 ≤ -r.val*∑ i,x i) (hv : (∑ i,x i^2) ≤ 4) :
    1-4/(5-1/2)^2 ≤ (iid r n).real {z | 1/2 ≤ signedSum x z} := by
  let P := iid r n
  let S := signedSum x
  have h := meas_ge_le_variance_div_sq (finite_memLp P S) (by norm_num : (0:ℝ)<5-1/2)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h'
  have sub : {z | (1/2:ℝ)≤S z}ᶜ ⊆ {z | 5-1/2 ≤ |S z-(∫ z,S z ∂P)|} := by
    intro z hz
    have hs : S z < 1/2 := lt_of_not_ge hz
    have hm := block_mean r x
    change (∫ z,S z ∂P) = _ at hm
    change 5-1/2 ≤ |S z-(∫ z,S z ∂P)|
    exact (show 5-1/2 ≤ -(S z-(∫ z,S z ∂P)) by linarith only [hmean,hs,hm]).trans (neg_le_abs _)
  have hh := (measureReal_mono (μ:=P) sub).trans h'
  rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet] at hh
  have hv' := (block_variance r x).trans hv
  change variance S P ≤ 4 at hv'
  linarith only [hh,div_le_div_of_nonneg_right hv' (by norm_num : (0:ℝ)≤(5-1/2)^2)]

theorem block_fluctuation (r : Bias) (hr : 0≤r.val) (x : Fin n → ℝ) (hx : ∀ i,0≤x i) (hmean : 5≤r.val*∑ i,x i) :
    1/8 ≤ (iid (AffineTesting.flip r) n).real {z | 1/2 ≤ signedSum x z} := by
  by_cases hv : (∑ i,x i^2) ≤ 4
  · exact (by norm_num : (1/8:ℝ) ≤ 1-4/(5-1/2)^2).trans
      (block_chebyshev (AffineTesting.flip r) x (by simpa [AffineTesting.flip] using hmean) hv)
  · have hpos : 4 < ∑ i,x i^2 := lt_of_not_ge hv
    have hV : (0:ℝ)<4*(∑ i,x i^2) := by linarith
    have he : 1/(4*(∑ i,x i^2)) ≤ 1/16 := (div_le_iff₀ hV).mpr (by linarith)
    have hrate : (1/8:ℝ) ≤ (1/6)*(1-1/(4*(∑ i,x i^2)))^2 := by
      nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤15/16) (show 15/16 ≤ 1-1/(4*(∑ i,x i^2)) by linarith)]
    apply ((hrate.trans (fair_paley x hpos))).trans
    let E := {z | (1/2:ℝ) ≤ signedSum x z}
    have hE : MeasurableSet E := (Set.to_countable _).measurableSet
    rw [← preimage_real (signs_map fun _ : Fin n ↦ fair) hE,
      ← preimage_real (signs_map fun _ : Fin n ↦ AffineTesting.flip r) hE]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro u hu
    change 1/2 ≤ signedSum x (signs (fun _ ↦ fair) u) at hu
    change 1/2 ≤ signedSum x (signs (fun _ ↦ AffineTesting.flip r) u)
    apply hu.trans
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (draw_mono (show (AffineTesting.flip r).val ≤ fair.val by dsimp [AffineTesting.flip,fair]; linarith) _) (hx i)

end LastIterate.Schedules
