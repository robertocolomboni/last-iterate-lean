module
public import LastIterate.Scalar.LevelMean
public import LastIterate.Scalar.Stationary
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The stationary risk tail follows from testing the drift at the actual
risk level. It is a geometric tail, not Markov applied to the mean risk. -/
@[expose] public section
namespace LastIterate.Scalar
open MeasureTheory Set
variable {a b η G : ℝ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : ℝ → Z → ℝ} {L : Z → ℝ}
namespace MomentLoss
variable (l : MomentLoss a b μ loss L)
include l

theorem stationary_excess_stoploss (hη : 0<η) (hG : 0≤G) (hb : ∀ z,L z≤G)
    {p u top : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    (hu : p≤u) (htop : ∀ x,x≤top) (π : Measure (Ivl a b)) [IsProbabilityMeasure π]
    (hf : ∀ᵐ x ∂π,u≤x) (hπ : (π.prod μ).map (fun q ↦ l.map η u q.1 q.2)=π) {t : ℝ} (ht : 0≤t) :
    (∫ x,max (populationRisk μ loss x-populationRisk μ loss u-t) 0 ∂π) ≤
    (5/2)*(η*G^2)*π.real {x : Ivl a b | t-η*G^2 ≤ populationRisk μ loss x-populationRisk μ loss u} := by
  let F (x : Ivl a b) := populationRisk μ loss x
  let S (x : Ivl a b) := F x-F u
  let A := {x | t-η*G^2 ≤ S x}
  change (∫ x,max (S x-t) 0 ∂π) ≤ (5/2)*(η*G^2)*π.real A
  by_cases hmax : t≤S top
  · have hcont : Continuous F := l.risk_lipschitz.continuous
    have hR : ContinuousOn (populationRisk μ loss) (Icc a b) := continuousOn_iff_continuous_domRestrict.mpr hcont
    have hr' := hR.mono (Icc_subset_Icc u.2.1 top.2.2)
    obtain ⟨w,⟨huw,hwt⟩,hw⟩ := intermediate_value_Icc (show (u:ℝ)≤(top:ℝ) from htop u) hr'
      (show F u+t∈Icc (F u) (F top) from ⟨by linarith,by linarith only [show t≤F top-F u from hmax]⟩)
    let v : Ivl a b := ⟨w,u.2.1.trans huw,hwt.trans top.2.2⟩
    have huv : u≤v := huw
    have hv : F v=F u+t := hw
    have hmono {x y : Ivl a b} (hx : u≤x) (hxy : x≤y) : F x≤F y :=
      l.risk_monotone_above hp (hu.trans hx) hxy
    have he : (∫ x,max (S x-t) 0 ∂π) = ∫ x,(if v≤x then F x-F v else 0) ∂π := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      have he' : S x-t = F x-F v := by unfold S; linarith only [hv]
      rw [he']; by_cases h : v≤x
      · simp only [h,↓reduceIte,max_eq_left (sub_nonneg.mpr (hmono huv h))]
      · simp only [h,↓reduceIte,max_eq_right (sub_nonpos.mpr (hmono hx (le_of_not_ge h)))]
    let B := {x : Ivl a b | (v:ℝ)-η*G ≤ x}
    have hLG : (∫ z,L z ∂μ) ≤ G := (integral_mono l.integral_lip (integrable_const G) hb).trans_eq (by simp)
    have hprob : π.real B ≤ π.real A := by
      apply ENNReal.toReal_mono (measure_ne_top π A)
      apply measure_mono_ae
      filter_upwards [hf] with x hx
      intro hbx
      change t-η*G^2 ≤ F x-F u
      rcases le_total v x with h|h
      · nlinarith only [hmono huv h,hv,mul_nonneg hη.le (sq_nonneg G)]
      · have hl := l.risk_lipschitz.dist_le_mul v x
        rw [Real.coe_toNNReal _ (integral_nonneg l.nonneg)] at hl
        change |F v-F x| ≤ _*|(v:ℝ)-x| at hl
        rw [abs_of_nonneg (sub_nonneg.mpr (show (x:ℝ)≤v from h))] at hl
        have h' := (le_abs_self _).trans hl
        have hG' := mul_le_mul_of_nonneg_right hLG (sub_nonneg.mpr (show (x:ℝ)≤v from h))
        have hwidth : (v:ℝ)-η*G ≤ x := hbx
        nlinarith only [hv,h',hG',mul_le_mul_of_nonneg_left hwidth hG]
    rw [he]
    have h := l.stationary_integral_drift hη hb u v huv π hf hπ
    have hmass := mul_le_mul_of_nonneg_left hprob (show 0≤5*(η*G)^2 by positivity)
    apply (mul_le_mul_iff_right₀ (by positivity : 0<2*η)).mp
    change 2*η*_ ≤ _
    change 2*η*_ ≤ 5*(η*G)^2*π.real B at h
    nlinarith only [h,hmass]
  · have he : (∫ x,max (S x-t) 0 ∂π)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hf] with x hx
      have h := l.risk_monotone_above hp (hu.trans hx) (htop x)
      exact max_eq_right (by dsimp [S,F] at *; linarith)
    rw [he]; positivity

theorem stationary_geometric_tail (hη : 0<η) (hG : 0<G) (hb : ∀ z,L z≤G)
    {p u top : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    (hu : p≤u) (htop : ∀ x,x≤top) (π : Measure (Ivl a b)) [IsProbabilityMeasure π]
    (hf : ∀ᵐ x ∂π,u≤x) (hπ : (π.prod μ).map (fun q ↦ l.map η u q.1 q.2)=π) (k : ℕ) :
    π.real {x : Ivl a b | 6*k*(η*G^2) ≤ populationRisk μ loss x-populationRisk μ loss u} ≤ (1/2:ℝ)^k := by
  let α := η*G^2
  let S (x : Ivl a b) := populationRisk μ loss x-populationRisk μ loss u
  have hα : 0<α := by dsimp [α]; positivity
  change π.real {x | 6*k*α≤S x} ≤ _
  induction k with
  | zero => simpa only [Nat.cast_zero,mul_zero,zero_mul,pow_zero] using (measureReal_le_one (μ:=π) (s:={x | 0≤S x}))
  | succ k ih =>
    let t := (6*k+1)*α
    have ht : 0≤t := by dsimp [t]; positivity
    have hc : Continuous (fun x ↦ max (S x-t) 0) :=
      ((l.risk_lipschitz.continuous.sub continuous_const).sub continuous_const).max continuous_const
    obtain ⟨C,hC⟩ := compact_bound hc
    have hi : Integrable (fun x ↦ max (S x-t) 0) π := test_int measurable_id hc.measurable hC
    have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x ↦ le_max_right (S x-t) 0) hi (5*α)
    have hs := l.stationary_excess_stoploss hη hG.le hb hp hu htop π hf hπ ht
    change _ ≤ (5/2)*α*π.real {x | t-α≤S x} at hs
    rw [show t-α=6*k*α by unfold t; ring] at hs
    have hprob : π.real {x | 6*(k+1:ℕ)*α≤S x} ≤ π.real {x | 5*α≤max (S x-t) 0} := by
      refine measureReal_mono ?_ (measure_ne_top π _)
      intro x hx
      change 5*α ≤ max (S x-t) 0
      apply le_trans _ (le_max_left ..)
      change 6*((k+1:ℕ):ℝ)*α ≤ S x at hx
      push_cast at hx; dsimp [t]; linarith
    rw [pow_succ]
    apply (mul_le_mul_iff_right₀ (by positivity : 0<5*α)).mp
    nlinarith only [hmark,hs,mul_le_mul_of_nonneg_left hprob (by positivity : 0≤5*α),
      mul_le_mul_of_nonneg_left ih (by positivity : 0≤(5/2)*α)]

theorem stationary_tail_exists (hη : 0<η) (hG : 0<G) (hb : ∀ z,L z≤G)
    {p u top : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p) (hu : p≤u) (htop : ∀ x,x≤top) :
    ∃ π : Measure (Ivl a b), IsProbabilityMeasure π ∧ (∀ᵐ x ∂π,u≤x) ∧
      (π.prod μ).map (fun q ↦ l.map η u q.1 q.2)=π ∧ ∀ k : ℕ,
      π.real {x : Ivl a b | 6*k*(η*G^2) ≤ populationRisk μ loss x-populationRisk μ loss u} ≤ (1/2:ℝ)^k := by
  obtain ⟨π,hπ,hfloor,hstation⟩ := Backward.stationary_law l η u top htop
  exact ⟨π,hπ,hfloor,hstation,fun k ↦ l.stationary_geometric_tail hη hG hb hp hu htop π hfloor hstation k⟩

end MomentLoss
end LastIterate.Scalar
