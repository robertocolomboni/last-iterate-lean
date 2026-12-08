module
public import LastIterate.Schedules.Main
import all LastIterate.Schedules.Main
import all LastIterate.Schedules.Physical
import all LastIterate.Schedules.Walk
import all LastIterate.Schedules.Coupling
import all LastIterate.Lower.AffineTesting
/-! Explicit feasibility/loss/optimizer and projected-SGD/prox instances,
and the stated impossibility of a universal simultaneous PAC constant. -/
public section
namespace LastIterate.Schedules
open Set Filter MeasureTheory AffineTesting ProbabilityTheory
universe u

theorem admissible_affine {D G : ℝ} (hD : 0≤D) (hG : 0≤G) (r : Bias) :
    PopulationLossOn (Icc 0 D) (signLaw r) (sampleLoss G) G := by
  refine ⟨?_,?_,?_,⟨0,⟨le_rfl,hD⟩,Integrable.of_finite⟩⟩
  · exact ((measurable_of_finite (fun b ↦ -G*Signs.sign b)).comp measurable_snd).mul
      (measurable_subtype_coe.comp measurable_fst)
  · intro z; refine ⟨convex_Icc ..,?_⟩; intro x _ y _ s t _ _ _
    simp only [sampleLoss,smul_eq_mul]; exact le_of_eq (by ring)
  · intro x _ y _ z
    simp only [sampleLoss,← mul_sub,abs_mul,abs_neg,abs_of_nonneg hG,Real.norm_eq_abs]
    cases z <;> simp [Signs.sign]

theorem prescribed_iid (r : Bias) (n : ℕ) : iIndepFun (fun i (z : Fin n → Bool) ↦ z i) (iid r n) ∧
    ∀ i : Fin n, (iid r n).map (fun z ↦ z i) = signLaw r :=
  ⟨iIndepFun_pi (X:=fun _ ↦ id) (fun _ ↦ aemeasurable_id),
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ signLaw r) i).map_eq⟩
theorem plus_atom (r : Bias) : (signLaw r).real {true} = (1-r.val)/2 := by
  rw [law_atom]; simp [weight,AffineTesting.flip]; ring

namespace Schedule
variable {U : Type*} [MeasurableSpace U] {n : ℕ} {D G : ℝ} (a : Schedule U n D)
theorem path_step (y : U × (Fin n → Bool)) (i : Fin n) :
    a.path G (i.val+1) y = clip D (a.path G i.val y - (a.η y.1 i:ℝ)*(-G*Signs.sign (y.2 i))) := by
  change clip D (a.path G i.val y+G*a.step y.1 i.val*Signs.sign (readSign y.2 i.val)) = _
  simp only [step,readSign,i.isLt,↓reduceDIte]; congr 1; ring
/-- The actual projected-slope method, defined at every prescribed input,
is not an assumed inhabitant of the behavioral rule type. -/
noncomputable def projectedRule (ν : Measure U) (hD : 0<D) (hG : 0≤G) : a.Rule ν G where
  W := a.path G
  terminal_meas := by
    change Measurable (fun y ↦ a.path G n y)
    simp_rw [a.scale_path hD hG]
    exact ((a.normalized G hD hG).output_meas n).const_mul _
  initial _ := ae_of_all _ fun _ ↦ rfl
  update _ := ae_of_all _ (a.path_step (G:=G))
theorem path_exact_prox {y : U × (Fin n → Bool)} (i : Fin n) (hη : 0<(a.η y.1 i:ℝ)) :
    IsMinOn (regularizedAffine (-G*Signs.sign (y.2 i)) (a.path G i.val y) (a.η y.1 i)) (Icc 0 D) (a.path G (i.val+1) y) := by
  rw [path_step]
  exact prox_argmin ((a.start y.1).2.1.trans (a.start y.1).2.2) hη _ _
end Schedule

theorem no_uniform_constant (C : ℝ) (hC : 0≤C) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ (D G : ℝ), 0<D → 0<G →
      ∀ (U : Type u) [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
        (a : Schedule U n D) (R : a.Rule ν G),
      ∃ (q : Bias) (δ : ℝ), |q.val|≤1/4 ∧ 0<δ ∧ δ≤1/16 ∧
        C*D*G*Real.sqrt (Real.log (Real.exp 1/δ)/n) <
          SmallStep.upperQuantile (ν.prod (iid q n)) (R.gap q) δ := by
  obtain ⟨c,n₁,hc,h⟩ := all_schedules.{u}
  have ht : Tendsto N atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₂,hh⟩ := eventually_atTop.mp (ht.eventually_gt_atTop ((C/c)^2))
  refine ⟨max 1 (max n₁ n₂),?_⟩
  intro n hn D G hD hG U _ ν _ a R
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr ((le_max_left ..).trans hn : 1≤n)
  obtain ⟨q,δ,hq,hd,hδ,hmiss⟩ := h n (((le_max_left n₁ n₂).trans (le_max_right ..)).trans hn) D G hD hG U ν a R
  refine ⟨q,δ,hq,hd,hδ,?_⟩
  have hl := hh n (((le_max_right n₁ n₂).trans (le_max_right ..)).trans hn)
  have hl' := Real.sqrt_lt_sqrt (sq_nonneg _) hl
  rw [Real.sqrt_sq (div_nonneg hC hc.le)] at hl'
  have hfact := (div_lt_iff₀ hc).mp hl'
  have hlog : 0<Real.log (Real.exp 1/δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith [Real.add_one_le_exp (1:ℝ)]))
  have hN := (sq_nonneg _).trans hl.le
  have hid : Real.sqrt (N n*Real.log (Real.exp 1/δ)/n) = Real.sqrt (N n)*Real.sqrt (Real.log (Real.exp 1/δ)/n) := by
    rw [mul_div_assoc,Real.sqrt_mul hN]
  apply lt_of_lt_of_le _ hmiss.2
  change _ < c*D*G*Real.sqrt (N n*_/n)
  rw [hid]
  have hs := mul_lt_mul_of_pos_right hfact (mul_pos (mul_pos hD hG) (Real.sqrt_pos.mpr (div_pos hlog hn')))
  linarith only [hs]
end LastIterate.Schedules
