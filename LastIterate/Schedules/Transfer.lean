module
public import LastIterate.Schedules.JointEntropy
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
/-! Data processing for the actual indicator, including null complements.
The exponent calibrates the true i.i.d. probability, not the auxiliary one. -/
public section
namespace LastIterate.Schedules
open MeasureTheory InformationTheory Set AffineTesting
open scoped ENNReal
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

theorem binary_log_bound {p q : ℝ} (hp : 0<p) (hp' : p<1) (hq : 0<q) (hq' : q≤1) :
    q*Real.log (1/p)-Real.log 2 ≤ q*Real.log (q/p)+(1-q)*Real.log ((1-q)/(1-p)) := by
  have he := Real.binEntropy_le_log_two (p:=q)
  simp only [Real.binEntropy,Real.log_inv] at he
  have hc : (1-q)*Real.log ((1-q)/(1-p)) = (1-q)*Real.log (1-q)-(1-q)*Real.log (1-p) := by
    by_cases h : 1-q=0
    · simp [h]
    · rw [Real.log_div h (sub_pos.mpr hp').ne']; ring
  rw [hc,Real.log_div hq.ne' hp.ne',one_div,Real.log_inv]
  have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq') (Real.log_nonpos (sub_pos.mpr hp').le (by linarith : 1-p≤1))
  linarith only [he,hn]

theorem indicator_entropy (Q P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (A : Set X) (hA : MeasurableSet A) (hQ : 0<Q.real A) {K : ℝ} (hK : 0≤K)
    (hkl : klDiv Q P ≤ ENNReal.ofReal K) :
    0<P.real A ∧ Q.real A*Real.log (1/P.real A) - Real.log 2 ≤ K := by
  classical
  have hac := (klDiv_ne_top_iff.mp ((lt_of_le_of_lt hkl ENNReal.ofReal_lt_top).ne)).1
  have hP : 0<P.real A := by
    by_contra! h
    have h0 := h.antisymm measureReal_nonneg
    have hp0 : P A=0 := by rw [← ofReal_measureReal (μ:=P),h0,ENNReal.ofReal_zero]
    simp only [measureReal_def,hac hp0,ENNReal.toReal_zero,lt_self_iff_false] at hQ
  refine ⟨hP,?_⟩
  have p₁ : P.real A ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have q₁ : Q.real A ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rcases lt_or_eq_of_le p₁ with hlt | he
  swap
  · rw [he]; simp; linarith [Real.log_nonneg (show (1:ℝ)≤2 by norm_num)]
  let g (x : X) := decide (x∈A)
  have hg : Measurable g := by
    have h : g = fun x ↦ if x∈A then true else false := by funext; simp [g]
    rw [h]; exact measurable_const.ite hA measurable_const
  have : IsProbabilityMeasure (P.map g) := ⟨by rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (Q.map g) := ⟨by rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hT : g ⁻¹' {true} = A := by ext; simp [g]
  have hF : g ⁻¹' {false} = Aᶜ := by ext; simp [g]
  have ht (μ : Measure X) : (μ.map g).real {true} = μ.real A := by rw [measureReal_def,Measure.map_apply hg (measurableSet_singleton _),hT]; rfl
  have hf (μ : Measure X) [IsProbabilityMeasure μ] : (μ.map g).real {false} = 1-μ.real A := by
    rw [measureReal_def,Measure.map_apply hg (measurableSet_singleton _),hF,← measureReal_def,probReal_compl_eq_one_sub hA]
  have hh := (klDiv_map_le Q P hg).trans hkl
  rw [atom_kl _ _ (hac.map hg),ENNReal.ofReal_le_ofReal_iff hK,Fintype.sum_bool] at hh
  simp only [atomRatio,ht,hf] at hh
  exact (binary_log_bound hP hlt hQ q₁).trans (by linarith only [hh])

noncomputable abbrev confidence (m ρ : ℝ) := (1/2:ℝ)*Real.exp (-128*(3*m*ρ^2+Real.log 2))
theorem confidence_bounds {m ρ : ℝ} (hm : 0≤m) : 0<confidence m ρ ∧ confidence m ρ≤1/16 := by
  have hlog := Real.log_nonneg (show (1:ℝ)≤2 by norm_num)
  have hh : -128*(3*m*ρ^2+Real.log 2) ≤ -(3*Real.log 2) := by nlinarith [mul_nonneg hm (sq_nonneg ρ)]
  have he := Real.exp_le_exp.mpr hh
  rw [Real.exp_neg,← show Real.log ((2:ℝ)^3) = 3*Real.log 2 by rw [Real.log_pow]; norm_num,
    Real.exp_log (by norm_num)] at he
  exact ⟨by unfold confidence; positivity, by unfold confidence; norm_num at he ⊢; linarith⟩

theorem confidence_log (m ρ : ℝ) :
    Real.log (Real.exp 1/confidence m ρ) = 1+Real.log 2+128*(3*m*ρ^2+Real.log 2) := by
  unfold confidence
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,one_div,Real.log_inv]; ring

namespace Prescription
variable (p : Prescription U)
theorem true_block_event (ν : Measure U) [IsProbabilityMeasure ν] (n : ℕ) (s : ℝ) (r : Bias)
    (hr : 0<r.val) (hr' : r.val≤1/4) (hs : 6/r.val<s) (hE : 1/2 ≤ ν.real (active p.γ n s)) :
    let m := ∫ u,blockLength p.γ n s r.val hr u ∂ν
    2*confidence m r.val ≤ (ν.prod (iid r n)).real (p.upperEvent n) := by
  let m := ∫ u,blockLength p.γ n s r.val hr u ∂ν
  let Q := p.auxJoint ν n s r hr
  let P := ν.prod (iid r n)
  let A := p.upperEvent n
  have hm : 0≤m := integral_nonneg fun u ↦ (length_range p.γ n s r.val hr u).1
  have hK : 0 ≤ 3*m*r.val^2 := by positivity
  have hh := p.selected_entropy ν n s r hr hr'
  have hQ : 1/128 ≤ Q.real A := p.aux_event ν n s r hr hr' hs hE
  have ⟨hP,h⟩ := indicator_entropy Q P A (p.upperEvent_meas n) (lt_of_lt_of_le (by norm_num) hQ)
    hK (hh.1.le.trans (ENNReal.ofReal_le_ofReal hh.2))
  have hpn : 0 ≤ Real.log (1/P.real A) :=
    Real.log_nonneg ((le_div_iff₀ hP).mpr (by simp))
  have hlog := mul_le_mul_of_nonneg_right hQ hpn
  simp only [one_div,Real.log_inv] at hlog h
  have he := Real.exp_le_exp.mpr (by linarith only [hlog,h] : -128*(3*m*r.val^2+Real.log 2) ≤ Real.log (P.real A))
  rw [Real.exp_log hP] at he
  change 2*((1/2)*_) ≤ P.real A
  linarith only [he]
end Prescription
end LastIterate.Schedules
