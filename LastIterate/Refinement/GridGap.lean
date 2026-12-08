module
public import LastIterate.Refinement.EnvelopeMoment
public import LastIterate.Refinement.Calibration
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Set Real Finset MeasureTheory Filter
open scoped BigOperators

theorem grid_halving_count {R a b : ℝ} (hR : 2≤R) (ha : 0<a) (hab : a≤b) (hgap : b≤(8*R^2)*a) :
    ∃ t : ℕ,halfScale b t≤a ∧ (t:ℝ)≤8*log (2*R) := by
  let q := b/a
  have hq : 1≤q := (one_le_div ha).mpr hab
  have hq0 : 0<q := zero_lt_one.trans_le hq
  let t := ⌈log q/log 2⌉₊
  have h2 : (1/2:ℝ)<log 2 := by linarith only [log_two_gt_d9]
  have h20 : (0:ℝ)<log 2 := by linarith only [h2]
  have hR0 : 0<R := by linarith
  have hlR : 0≤log R := log_nonneg (by linarith)
  have hqL : log q≤3*log 2+2*log R := by
    have hd := log_le_log hq0 ((div_le_iff₀ ha).mpr hgap)
    rw [log_mul (by norm_num : (8:ℝ)≠0) (by positivity),show (8:ℝ)=2^3 by norm_num,log_pow,log_pow] at hd
    norm_num at hd ⊢; exact hd
  have hlg := log_nonneg hq
  have hcl : log q/log 2≤t := Nat.le_ceil _
  have hcu : (t:ℝ)<log q/log 2+1 := Nat.ceil_lt_add_one (div_nonneg hlg h20.le)
  have hpower : q≤(2:ℝ)^t := by
    calc
      q = exp (log q) := (exp_log hq0).symm
      _ ≤ exp ((t:ℝ)*log 2) := exp_le_exp.mpr ((div_le_iff₀ h20).mp hcl)
      _ = _ := by rw [exp_nat_mul,exp_log (by norm_num)]
  refine ⟨t,(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · exact ((div_le_iff₀ ha).mp hpower).trans_eq (mul_comm ..)
  · rw [log_mul (by norm_num) hR0.ne']
    have ht : log q/log 2≤2*log q := (div_le_iff₀ h20).mpr (by nlinarith only [mul_nonneg hlg (sub_nonneg.mpr h2.le)])
    linarith only [h2,hlR,hcu,ht,hqL]

variable {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
theorem log_grid_gap_moment (o : ProxObjective H F) (hLip : ∀ x∈H,∀ y∈H,|F x-F y|≤‖x-y‖)
    (X : ℕ → Ω → Euc d) {n k : ℕ} (hkn : k≤n) (hm : Measurable (X n)) (hx : ∀ w,X n w∈H)
    {m : MeasurableSpace Ω} (hmle : m≤mΩ) (E : Set Ω) (K : ℝ)
    (hRi : ∀ j,0<j → j≤k → Integrable (fun w ↦ (rowRadius o X n j w)^4/(j:ℝ)^2) P)
    (hR : ∀ j,0<j → j≤k → ∀ᵐ w ∂P,w∈E → P[fun v ↦ (rowRadius o X n j v)^4/(j:ℝ)^2 | m] w≤K)
    {a b R : ℝ} (hr : 2≤R) (ha : 0<a) (hab : a≤b) (hbk : b≤k) (hgap : b≤(8*R^2)*a) :
    let Δ w := moreau o a ha (X n w)-moreau o b (ha.trans_le hab) (X n w)
    Integrable (fun w ↦ (Δ w)^2) P ∧ ∀ᵐ w ∂P,w∈E → P[fun u ↦ (Δ u)^2 | m] w≤64*log (2*R)^2*max 1 K := by
  intro Δ
  let := mΩ
  obtain ⟨t,ht,hlog⟩ := grid_halving_count hr ha hab hgap
  obtain ⟨hi,hmom⟩ := envelope_window_moment o hLip X hkn hm hx hmle E K hRi hR (ha.trans_le hab) hab hbk t ht
  refine ⟨hi,?_⟩
  filter_upwards [hmom] with w hw; intro he
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg t : (0:ℝ)≤t) hlog 2
  have hmax : 0≤max 1 K := zero_le_one.trans (le_max_left ..)
  exact (hw he).trans ((mul_le_mul_of_nonneg_right hs hmax).trans_eq (by ring))
end LastIterate.Refinement
