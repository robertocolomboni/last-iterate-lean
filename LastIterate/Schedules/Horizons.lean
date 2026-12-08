module
public import LastIterate.Schedules.Geometric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Both manuscript grids, including count, confidence range and eventuality.
N denotes log(n), H denotes log log(n). The log parametrization is also
identified explicitly with the published power/square-root endpoints. -/
public section
namespace LastIterate.Schedules
open Filter Set MeasureTheory AffineTesting
open scoped Topology

noncomputable abbrev N (n : ℕ) := Real.log n
noncomputable abbrev H (n : ℕ) := Real.log (N n)
structure Horizon (n : ℕ) : Prop where
  large : (32:ℝ)≤n
  log_large : 260≤N n
  loglog_large : 1000000≤H n
  first : H n≤N n/64
  second : Real.log (H n)≤H n/64

theorem eventually_horizon : ∀ᶠ n : ℕ in atTop, Horizon n := by
  have hN : Tendsto N atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH : Tendsto H atTop atTop := Real.tendsto_log_atTop.comp hN
  have ht : Tendsto (fun x : ℝ ↦ Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : ∀ᶠ x : ℝ in atTop,Real.log x≤x/64 := by
    filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1/64),eventually_gt_atTop (0:ℝ)] with x hx hx'
    linarith only [(div_lt_iff₀ hx').mp hx]
  filter_upwards [eventually_ge_atTop (32:ℕ),hN.eventually_ge_atTop 260,hH.eventually_ge_atTop 1000000,
    hN.eventually hcomp,hH.eventually hcomp] with n hn hN' hH' h1 h2
  exact ⟨by exact_mod_cast hn,hN',hH',h1,h2⟩

theorem budget_from_log {n : ℕ} {L S : ℝ} (hn : 0<(n:ℝ)) (hL : 0<L) (h : Real.log L+2*S≤N n) :
    L*(Real.exp S)^2≤n := by
  apply (Real.log_le_log_iff (mul_pos hL (sq_pos_of_pos (Real.exp_pos _))) hn).mp
  simpa only [Real.log_mul hL.ne' (sq_pos_of_pos (Real.exp_pos _)).ne',Real.log_pow,Real.log_exp,Nat.cast_ofNat] using h
noncomputable abbrev mainS (n : ℕ) := N n/4
noncomputable abbrev mainA := -Real.log 4
noncomputable abbrev mainB (n : ℕ) := -N n/8
noncomputable abbrev polyS (n : ℕ) := N n/2-H n/4
noncomputable abbrev polyA (n : ℕ) := (H n-N n)/2
noncomputable abbrev polyB (n : ℕ) := H n/3-N n/2

theorem main_formula {n : ℕ} (hn : 0<(n:ℝ)) :
    Real.exp (mainS n) = (n:ℝ)^(1/4:ℝ) ∧
    Real.exp mainA = 1/4 ∧ Real.exp (mainB n) = (n:ℝ)^(-(1/8:ℝ)) := by
  simp only [mainS,mainA,mainB,N,Real.rpow_def_of_pos hn,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<4)]
  constructor
  · congr 1; ring
  · exact ⟨by norm_num,by congr 1; ring⟩
theorem poly_formula {n : ℕ} (hn : 0<(n:ℝ)) (hN : 0<N n) :
    Real.exp (polyS n) = Real.sqrt n/(N n)^(1/4:ℝ) ∧
    Real.exp (polyA n) = Real.sqrt (N n/(n:ℝ)) ∧
    Real.exp (polyB n) = (N n)^(1/3:ℝ)/Real.sqrt n := by
  have hs : Real.sqrt n = Real.exp (N n/2) := by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn]; congr 1; ring
  have ha : Real.sqrt (N n/(n:ℝ)) = Real.exp ((H n-N n)/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (div_pos hN hn),Real.log_div hN.ne' hn.ne']; congr 1; ring
  rw [hs,ha]
  simp only [polyS,polyA,polyB,Real.exp_sub,Real.rpow_def_of_pos hN,← show Real.log (N n) = H n from rfl]
  constructor
  · congr 2; ring
  · exact ⟨trivial,by congr 2; ring⟩

noncomputable def main_grid {n : ℕ} (h : Horizon n) : Grid n (N n) (Real.exp (mainS n)) False := by
  have hn : 0<(n:ℝ) := by linarith [h.large]
  have hN : 0<N n := by linarith [h.log_large]
  have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  have h6 := Real.log_le_sub_one_of_pos (show (0:ℝ)<6 by norm_num)
  apply logarithmic_grid (A:=mainA) (B:=mainB n) hn hN
  · unfold mainA mainB; linarith [h.log_large]
  · unfold mainA mainB; linarith [h.log_large]
  · exact le_rfl
  · unfold mainS mainB; linarith [h.log_large]
  · change H n ≤ N n+2*(-N n/8); linarith [h.first]
  · exact False.elim

noncomputable def poly_grid {n : ℕ} (h : Horizon n) : Grid n (H n) (Real.exp (polyS n)) True := by
  have hn : 0<(n:ℝ) := by linarith [h.large]
  have hH : 0<H n := by linarith [h.loglog_large]
  have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  have h6 := Real.log_le_sub_one_of_pos (show (0:ℝ)<6 by norm_num)
  apply logarithmic_grid (A:=polyA n) (B:=polyB n) hn hH
  · unfold polyA polyB; linarith
  · unfold polyA polyB; linarith
  · unfold polyA; linarith [h.first,h.log_large]
  · unfold polyS polyB; linarith [h.loglog_large]
  · change Real.log (H n)≤N n+2*(H n/3-N n/2); linarith [h.second]
  · intro _
    refine ⟨?_,h.log_large,?_⟩
    · unfold polyA polyB; linarith [h.loglog_large]
    · change N n+2*((H n-N n)/2)≤H n; linarith

namespace Prescription
variable {U : Type*} [MeasurableSpace U] (p : Prescription U)
theorem normalized_all {n : ℕ} (h : Horizon n) (ν : Measure U) [IsProbabilityMeasure ν] :
    ∃ (q : Bias) (δ : ℝ), |q.val|≤1/4 ∧ 0<δ ∧ δ≤1/16 ∧
      δ < (ν.prod (iid q n)).real {y | rate n (N n) δ ≤ excessRisk (Icc 0 1) (signLaw q) (sampleLoss 1) (p.output n y)} := by
  have hn : 0<(n:ℝ) := by linarith [h.large]
  have hN : 0<N n := by linarith [h.log_large]
  have hs : 1≤Real.exp (mainS n) := Real.one_le_exp (by unfold mainS; positivity)
  have hb := budget_from_log hn hN (S:=mainS n) (by change H n+2*(N n/4)≤N n; linarith [h.first])
  obtain ⟨q,δ,hq,hδ,hδ',_,hprob⟩ := p.calibrated ν h.large hN.le hs hb (main_grid h)
  exact ⟨q,δ,hq,hδ,hδ',hprob⟩
theorem normalized_poly {n : ℕ} (h : Horizon n) (ν : Measure U) [IsProbabilityMeasure ν] :
    ∃ (q : Bias) (δ : ℝ), |q.val|≤1/4 ∧ 0<δ ∧ 1/(n:ℝ)≤δ ∧ δ≤1/16 ∧
      δ < (ν.prod (iid q n)).real {y | rate n (H n) δ ≤ excessRisk (Icc 0 1) (signLaw q) (sampleLoss 1) (p.output n y)} := by
  have hn : 0<(n:ℝ) := by linarith [h.large]
  have hH : 0<H n := by linarith [h.loglog_large]
  have hs : 1≤Real.exp (polyS n) := Real.one_le_exp (by unfold polyS; linarith [h.first,h.log_large])
  have hb := budget_from_log hn hH (S:=polyS n) (by unfold polyS; linarith [h.second])
  obtain ⟨q,δ,hq,hδ,hδ',hl,hprob⟩ := p.calibrated ν h.large hH.le hs hb (poly_grid h)
  exact ⟨q,δ,hq,hδ,hl trivial,hδ',hprob⟩
end Prescription
end LastIterate.Schedules
