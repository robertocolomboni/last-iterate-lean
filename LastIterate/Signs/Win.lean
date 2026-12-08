module

public import LastIterate.Signs.Crossing
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # One-sided fluctuation (`sign:win`): tail integration and Paley–Zygmund -/

public section
namespace LastIterate.Signs

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

private theorem finite_layers (n : ℕ) {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 ≤ y)
    (hcap : y ≤ n * c) :
    y^2 ≤ ∑ j ∈ Finset.range n, (if (j : ℝ) * c < y then (2*(j:ℝ)+1)*c^2 else 0) := by
  induction n generalizing y with
  | zero =>
    have he : y = 0 := le_antisymm (by simpa using hcap) hy
    simp [he]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases h : (k:ℝ)*c < y
    · rw [ite_eq_left h]
      have hlow := ih (mul_nonneg (Nat.cast_nonneg k) hc.le) (le_rfl : (k:ℝ)*c ≤ k*c)
      have he : (∑ j ∈ Finset.range k, (if (j:ℝ)*c < (k:ℝ)*c then (2*(j:ℝ)+1)*c^2 else 0)) =
          ∑ j ∈ Finset.range k, (if (j:ℝ)*c < y then (2*(j:ℝ)+1)*c^2 else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Finset.mem_range.mp hj) : (j:ℝ)<k) hc
        simp only [ite_eq_left hjk, ite_eq_left (hjk.trans h)]
      rw [he] at hlow
      have hs := pow_le_pow_left₀ hy hcap 2
      rw [Nat.cast_succ] at hs
      linarith only [hs, hlow]
    · rw [ite_eq_right h, add_zero]
      exact ih hy (le_of_not_gt h)

private theorem geom_layer_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (2*(j:ℝ)+1) * (1/2:ℝ)^j) ≤ 6 := by
  have he (k : ℕ) : (∑ j ∈ Finset.range k, (2*(j:ℝ)+1) * (1/2:ℝ)^j) +
      (4*(k:ℝ)+6)*(1/2:ℝ)^k = 6 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ]
      linarith only [ih]
  linarith only [he n, show 0 ≤ (4*(n:ℝ)+6)*(1/2:ℝ)^n by positivity]

/-- Geometric-tail integration on finitely many layers: no integrability
of a square is assumed from an L¹ increment law. The deterministic upper
increment bound gives the needed one-sided truncation directly. -/
theorem positive_second_moment {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) (hb : ∀ᵐ t ∂ν, t ≤ (1 : ℝ)) {n : ℕ} (ha : 1 ≤ blockAbs ν n) :
    let Y := fun u : Fin n → ℝ ↦ max (∑ i, u i) 0
    Integrable (fun u ↦ Y u ^ 2) (rows ν n) ∧ (∫ u, Y u^2 ∂rows ν n) ≤ 24 * (blockAbs ν n)^2 := by
  let a := blockAbs ν n
  let c := a + 1
  let Y (u : Fin n → ℝ) := max (∑ i, u i) 0
  let P := rows ν n
  have ha' : 1 ≤ a := ha
  have hc' : 0 < c := by dsimp [c]; linarith only [ha']
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hYn (u : Fin n → ℝ) : 0 ≤ Y u := le_max_right _ _
  have hup : ∀ᵐ u ∂P, Y u ≤ n := by
    have he (i : Fin n) : ∀ᵐ u ∂P, u i ≤ 1 :=
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hb
    filter_upwards [ae_all_iff.mpr he] with u hu
    apply max_le _ (Nat.cast_nonneg n)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hu i)
  have hY2 : Integrable (fun u ↦ Y u ^ 2) P := by
    apply (integrable_const ((n : ℝ)^2)).mono' ((hY.pow_const 2).aestronglyMeasurable)
    filter_upwards [hup] with u hu
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Y u))] using pow_le_pow_left₀ (hYn u) hu 2
  refine ⟨hY2, ?_⟩
  let C (j : ℕ) := (2*(j:ℝ)+1)*c^2
  let S (j : ℕ) := {u : Fin n → ℝ | (j:ℝ)*c < Y u}
  have hmS (j : ℕ) : MeasurableSet (S j) := measurableSet_lt measurable_const hY
  have hiS (j : ℕ) : Integrable ((S j).indicator (fun _ ↦ C j)) P :=
    (integrable_const _).indicator (hmS j)
  have hp (j : ℕ) : P.real (S j) ≤ (1/2:ℝ)^j := by
    apply le_trans _ (crossing_geometric hi hc hb (by linarith only [ha] : 0 < blockAbs ν n) j)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro u hu
    have hpeak : Y u ≤ walkPeak n u := max_le (sum_le_walkPeak n u) (walkPeak_nonneg n u)
    change (j:ℝ)*c < 0+walkPeak n u
    simpa only [zero_add] using (show (j:ℝ)*c < Y u from hu).trans_le hpeak
  have hint := integral_mono_ae hY2 (integrable_finsetSum (Finset.range n) (fun j _ ↦ hiS j))
    (by
      filter_upwards [hup] with u hu
      have hn := mul_le_mul_of_nonneg_left (show 1 ≤ c by dsimp [c]; linarith only [ha']) (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
      have hh := finite_layers n hc' (hYn u) (hu.trans (by simpa using hn))
      simpa only [S, C, Set.indicator, Set.mem_ofPred_eq] using hh)
  rw [integral_finsetSum (Finset.range n) (fun j _ ↦ hiS j)] at hint
  have hiC (j : ℕ) : (∫ u, (S j).indicator (fun _ ↦ C j) u ∂P) = C j * P.real (S j) := by
    rw [integral_indicator_const _ (hmS j), smul_eq_mul, mul_comm]
  simp_rw [hiC] at hint
  have hbound := Finset.sum_le_sum (s := Finset.range n) (fun j _ ↦
    mul_le_mul_of_nonneg_left (hp j) (show 0 ≤ C j by dsimp [C]; positivity))
  have he : (∑ j ∈ Finset.range n, C j * (1/2:ℝ)^j) =
      c^2 * ∑ j ∈ Finset.range n, (2*(j:ℝ)+1)*(1/2:ℝ)^j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [C]; ring
  rw [he] at hbound
  have hgeom := mul_le_mul_of_nonneg_left (geom_layer_sum n) (sq_nonneg c)
  have hcsq := pow_le_pow_left₀ hc'.le (show c ≤ 2*a by dsimp [c]; linarith only [ha']) 2
  change (∫ u, Y u^2 ∂P) ≤ 24*a^2
  linarith only [hint, hbound, hgeom, hcsq]

/-- Paley–Zygmund in a second-moment-upper-bound form. If m=EY>t>=0 and
EY²<=B, then (m-t)²<=B*Pr(Y>=t). The quadratic inequality below is the
Cauchy–Schwarz step on the threshold event, with no claim about other tails. -/
theorem paley_zygmund_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (hi : Integrable Y P) (hi2 : Integrable (fun ω ↦ Y ω^2) P)
    {t B : ℝ} (ht : 0 ≤ t) (hm : t < ∫ ω, Y ω ∂P) (hB : 0 < B)
    (hB2 : (∫ ω, Y ω^2 ∂P) ≤ B) :
    ((∫ ω, Y ω ∂P)-t)^2 ≤ B * P.real {ω | t ≤ Y ω} := by
  let d := (∫ ω, Y ω ∂P)-t
  have hd : 0 < d := sub_pos.mpr hm
  let A := {ω | t ≤ Y ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hY
  have hI : Integrable (A.indicator (fun _ ↦ B^2)) P := (integrable_const _).indicator hA
  have h := integral_mono ((hi.sub (integrable_const t)).const_mul (2*B*d)) ((hi2.const_mul (d^2)).add hI)
    (fun ω ↦ by
      change 2*B*d*(Y ω - t) ≤ d^2*(Y ω)^2 + A.indicator (fun _ ↦ B^2) ω
      by_cases hw : ω ∈ A
      · rw [Set.indicator_of_mem hw]
        nlinarith only [sq_nonneg (d*Y ω-B), mul_nonneg (mul_nonneg hB.le hd.le) ht]
      · rw [Set.indicator_of_notMem hw, add_zero]
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_ge hw))).trans
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  simp only [Pi.add_apply, Pi.sub_apply, integral_add (hi2.const_mul _) hI,
    integral_const_mul, integral_sub hi (integrable_const t), integral_const, probReal_univ,
    integral_indicator_const _ hA, smul_eq_mul, one_mul] at h
  change 2*B*d*d ≤ d^2*(∫ ω, Y ω^2 ∂P) + P.real A * B^2 at h
  apply (mul_le_mul_iff_right₀ hB).mp
  change B*d^2 ≤ B*(B*P.real A)
  linarith only [h, mul_le_mul_of_nonneg_left hB2 (sq_nonneg d)]

/-- One-sided fluctuation in the scalar canonical product law. The source
normalization essSup(X)=1 is only used as an a.e. upper bound by one.
Explicit universal constants are gamma=1/4 and p=1/384. -/
theorem sign_win_scalar {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hc : (∫ t : ℝ, t ∂ν) = 0) (hb : ∀ᵐ t ∂ν, t ≤ (1 : ℝ)) {n : ℕ} (ha : 1 ≤ blockAbs ν n) :
    (1/384 : ℝ) ≤ (rows ν n).real {u : Fin n → ℝ | blockAbs ν n / 4 ≤ ∑ i, u i} := by
  let a := blockAbs ν n
  let Y (u : Fin n → ℝ) := max (∑ i, u i) 0
  have ha' : 0 < a := by dsimp [a]; linarith only [ha]
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hYi : Integrable Y (rows ν n) := (sum_integrable hi n).pos_part
  have hmean : (∫ u, Y u ∂rows ν n) = a/2 := by simpa [positiveEnd, Y, a] using positiveEnd_zero_eq hi hc n
  obtain ⟨hi2, hv⟩ := positive_second_moment hi hc hb ha
  have hsmall := paley_zygmund_bound hY hYi hi2 (show 0 ≤ a/4 by positivity)
    (by rw [hmean]; linarith only [ha']) (by positivity : 0 < 24*a^2) hv
  rw [hmean] at hsmall
  have he : {u : Fin n → ℝ | a/4 ≤ Y u} = {u | a/4 ≤ ∑ i, u i} := by
    ext u
    simp only [Y, Set.mem_ofPred_eq, le_max_iff, or_iff_left (by linarith only [ha'] : ¬ a/4 ≤ 0)]
  rw [he] at hsmall
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < a^2)).mp
  change a^2*(1/384) ≤ a^2*(rows ν n).real {u : Fin n → ℝ | a/4 ≤ ∑ i, u i}
  linarith only [hsmall]

/-- The paper's b_X(v). Extended reals represent an infinite upper support
without imposing an a priori upper bound on directions. -/
@[expose] noncomputable def projectionEssSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (v : E) : EReal :=
  essSup (fun x : E ↦ ((⟪v,x⟫ : ℝ) : EReal)) μ

/-- Manuscript `sign:win`, in the original finite-sample probability space.
Only n independent copies are required. The essential-supremum normalization
and the lower bound on the first absolute moment are the hypotheses in the
source; no per-direction small-ball probability or L² assumption is input. -/
theorem sign_win_projection_fin {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → E} (hiid : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hi : Integrable id μ) (hc : (∫ x : E, x ∂μ) = 0) (v : E)
    (hb : projectionEssSup μ v = 1) (ha : 1 ≤ ∫ ω, |⟪v, ∑ i, X i ω⟫| ∂P) :
    (1/384 : ℝ) ≤ P.real {ω | (∫ s, |⟪v, ∑ i, X i s⟫| ∂P) / 4 ≤ ⟪v, ∑ i, X i ω⟫} := by
  let L := innerSL ℝ v
  let ν := μ.map L
  have hL : MeasurePreserving L μ ν := ⟨L.continuous.measurable, rfl⟩
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hI : Integrable id ν := (hL.integrable_comp aestronglyMeasurable_id).mp (L.integrable_comp hi)
  have hC : (∫ t : ℝ, t ∂ν) = 0 := by
    rw [← hL.hasLaw.integral_eq]
    simpa only [id_eq, hc, map_zero] using L.integral_comp_comm hi
  have htop : ∀ᵐ x ∂μ, ((⟪v,x⟫ : ℝ) : EReal) ≤ projectionEssSup μ v :=
    ae_le_essSup (f := fun x : E ↦ ((⟪v,x⟫ : ℝ) : EReal))
  have hcap : ∀ᵐ t ∂ν, t ≤ (1 : ℝ) := by
    apply (ae_map_iff hL.aemeasurable (measurableSet_le measurable_id measurable_const)).mpr
    filter_upwards [htop] with x hx
    rw [hb] at hx
    exact EReal.coe_le_coe_iff.mp hx
  have hind := hiid.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)
  have hproj := fun i ↦ hL.comp_hasLaw (hlaw i)
  have hmean : (∫ ω, |⟪v, ∑ i, X i ω⟫| ∂P) = blockAbs ν n := by
    simpa only [inner_sum, Function.comp_apply, L, innerSL_apply_apply] using iid_abs_sum_fin_eq hind hproj
  rw [hmean] at ha ⊢
  have hmeasure := (hind.hasLaw_pi hproj).measureReal_eq
    (p := fun u : Fin n → ℝ ↦ blockAbs ν n / 4 ≤ ∑ i, u i) (measurableSet_le measurable_const (by fun_prop))
  simp only [Function.comp_apply, L, innerSL_apply_apply, ← inner_sum] at hmeasure
  rw [hmeasure]
  exact sign_win_scalar hI hC hcap ha

end LastIterate.Signs
