module

public import LastIterate.Lower.AffineTesting
public import LastIterate.Signs.Rademacher
import all LastIterate.Lower.AffineTesting
import Mathlib.Tactic.Positivity

/-! Prescribed affine-slope schedules: normalized interval projection and
the original optimizer, scale, and simultaneous coupling (4219–4247). -/

public section
namespace LastIterate.Schedules
open Set MeasureTheory AffineTesting Signs
open scoped BigOperators

def clip (D x : ℝ) := min (max x 0) D
theorem clip_mem {D : ℝ} (hD : 0≤D) (x : ℝ) : clip D x ∈ Icc 0 D :=
  ⟨le_min (le_max_right ..) hD,min_le_right ..⟩
theorem clip_id {D x : ℝ} (hx : x ∈ Icc 0 D) : clip D x = x := by rw [clip,max_eq_left hx.1,min_eq_left hx.2]
theorem clip_mono (D : ℝ) : Monotone (clip D) := fun _ _ h ↦ min_le_min (max_le_max h le_rfl) le_rfl
theorem clip_lip (D x y : ℝ) : |clip D x-clip D y| ≤ |x-y| := by
  apply (abs_min_sub_min_le_max ..).trans
  exact max_le (abs_max_sub_max_le_abs ..) (by simp)

theorem clip_scale {D : ℝ} (hD : 0<D) (x : ℝ) : clip D (D*x) = D*clip 1 x := by
  simp only [clip,mul_min_of_nonneg _ _ hD.le,mul_max_of_nonneg _ _ hD.le,mul_zero,mul_one]

theorem clip_saturate {x t : ℝ} (hx : x ∈ Icc 0 1) (_ht : 0≤t) (z : Bool) :
    clip 1 (x+t*sign z) = clip 1 (x+min t 1*sign z) := by
  rcases le_total t 1 with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    cases z <;> simp only [sign,Bool.false_eq_true,↓reduceIte,mul_neg,mul_one,clip]
    · rw [max_eq_right (by linarith [hx.2]),max_eq_right (by linarith [hx.2])]
    · rw [max_eq_left (by linarith [hx.1]),max_eq_left (by linarith [hx.1]),
        min_eq_right (by linarith [hx.1]),min_eq_right (by linarith [hx.1])]

theorem clip_reflect (x : ℝ) : clip 1 (1-x) = 1-clip 1 x := by
  rcases le_total x 0 with h|h
  · simp [clip,max_eq_right h,max_eq_left (by linarith : 0≤1-x),min_eq_right (by linarith : 1≤1-x)]
  · rcases le_total x 1 with h'|h'
    · rw [clip_id ⟨by linarith,by linarith⟩,clip_id ⟨h,h'⟩]
    · simp [clip,max_eq_left h,min_eq_right h',max_eq_right (by linarith : 1-x≤0)]

noncomputable def walk (D x : ℝ) (γ : ℕ → ℝ) (z : ℕ → Bool) : ℕ → ℝ
  | 0 => x
  | t+1 => clip D (walk D x γ z t+γ t*sign (z t))

theorem walk_mem {D x : ℝ} (hx : x ∈ Icc 0 D) (γ : ℕ → ℝ) (z : ℕ → Bool) :
    ∀ t, walk D x γ z t ∈ Icc 0 D
  | 0 => hx
  | _+1 => clip_mem (hx.1.trans hx.2) _

/-- Dimensionful schedule normalization and endpoint saturation. -/
theorem walk_scale {D G x : ℝ} (hD : 0<D) (hG : 0≤G) (hx : x ∈ Icc 0 D)
    (η : ℕ → ℝ) (hη : ∀ t, 0≤η t) (z : ℕ → Bool) (t : ℕ) :
    walk D x (fun i ↦ G*η i) z t =
      D*walk 1 (x/D) (fun i ↦ min (G*η i/D) 1) z t := by
  have hx' : x/D ∈ Icc 0 1 := ⟨div_nonneg hx.1 hD.le,(div_le_one hD).mpr hx.2⟩
  induction t with
  | zero => simp [walk,field]
  | succ t ih =>
    simp only [walk,ih]
    let a := walk 1 (x/D) (fun i ↦ min (G*η i/D) 1) z t
    have ha : a ∈ Icc 0 1 := walk_mem hx' _ _ _
    change clip D (D*a+G*η t*sign (z t)) = _
    rw [show D*a+G*η t*sign (z t)=D*(a+(G*η t/D)*sign (z t)) by field_simp,
      clip_scale hD,clip_saturate ha (div_nonneg (mul_nonneg hG (hη _)) hD.le)]

theorem walk_mono {D x y : ℝ} (hxy : x≤y) {γ : ℕ → ℝ} (hγ : ∀ i,0≤γ i) (z w : ℕ → Bool)
    {t : ℕ} (hz : ∀ i<t, sign (z i)≤sign (w i)) :
    walk D x γ z t ≤ walk D y γ w t := by
  induction t with
  | zero => exact hxy
  | succ t ih => exact clip_mono D (add_le_add (ih fun i hi ↦ hz i (by omega))
      (mul_le_mul_of_nonneg_left (hz t (by omega)) (hγ _)))

theorem sign_flip (z : Bool) : sign (!z) = -sign z := by cases z <;> simp [sign]
theorem walk_reflect (x : ℝ) (γ : ℕ → ℝ) (z : ℕ → Bool) (t : ℕ) :
    walk 1 (1-x) γ (fun i ↦ !(z i)) t = 1-walk 1 x γ z t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [walk,ih,sign_flip]; rw [show 1-_+γ t*(-sign (z t)) = 1-(walk 1 x γ z t + γ t*sign (z t)) by ring,clip_reflect]

theorem walk_coupling {D x : ℝ} {γ : ℕ → ℝ} (hγ : ∀ i,0≤γ i) (z w : ℕ → Bool) (t : ℕ) :
    |walk D x γ z t - walk D x γ w t| ≤ ∑ i ∈ Finset.range t, (if z i = w i then 0 else 2*γ i) := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    apply (clip_lip ..).trans
    rw [show walk D x γ z t+γ t*sign (z t)-(walk D x γ w t+γ t*sign (w t)) =
      (walk D x γ z t-walk D x γ w t) + γ t*(sign (z t)-sign (w t)) by ring]
    apply (abs_add_le ..).trans (add_le_add ih ?_)
    rw [abs_mul,abs_of_nonneg (hγ t)]
    cases hz : z t <;> cases hw : w t <;> norm_num [sign,mul_comm]

/-- The manuscript's sign convention: bias +rho means E[Z]=-rho. -/
noncomputable abbrev signLaw (r : Bias) := law (AffineTesting.flip r)
noncomputable abbrev sampleLoss (G x : ℝ) (b : Bool) := -G*sign b*x

theorem affine_risk (r : Bias) (G x : ℝ) : populationRisk (signLaw r) (sampleLoss G) x = G*r.val*x := by
  rw [populationRisk,signLaw,law,integral_add_measure]
  · simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (weight_nonneg _ _)]
    simp [sampleLoss,sign,weight,AffineTesting.flip]; ring
  all_goals apply Integrable.smul_measure <;> simp

theorem excess_eq {D G : ℝ} (hD : 0≤D) (hG : 0≤G) (r : Bias) (x : ℝ) :
    excessRisk (Icc 0 D) (signLaw r) (sampleLoss G) x =
      if 0≤r.val then G*r.val*x else G*(-r.val)*(D-x) := by
  by_cases h : 0≤r.val
  · have hm : IsMinOn (populationRisk (signLaw r) (sampleLoss G)) (Icc 0 D) 0 :=
      isMinOn_iff.mpr fun y hy ↦ by rw [affine_risk,affine_risk,mul_zero]; exact mul_nonneg (mul_nonneg hG h) hy.1
    rw [excessRisk,optimalRisk_eq_of_min (show (0:ℝ) ∈ Icc 0 D from ⟨le_rfl,hD⟩) hm,affine_risk,affine_risk]
    simp [h]
  · have hm : IsMinOn (populationRisk (signLaw r) (sampleLoss G)) (Icc 0 D) D := isMinOn_iff.mpr fun y hy ↦ by
      rw [affine_risk,affine_risk]; exact mul_le_mul_of_nonpos_left hy.2 (mul_nonpos_of_nonneg_of_nonpos hG (le_of_not_ge h))
    rw [excessRisk,optimalRisk_eq_of_min (show D ∈ Icc 0 D from ⟨hD,le_rfl⟩) hm,affine_risk,affine_risk]
    simp [h]; ring

end LastIterate.Schedules
