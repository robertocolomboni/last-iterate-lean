module
public import LastIterate.Schedules.Physical
import all LastIterate.Schedules.Physical
import all LastIterate.Schedules.Calibration
import all LastIterate.Schedules.Walk

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Schedules
open MeasureTheory AffineTesting Filter Set
universe u

theorem interval_start_radius {D x w : ℝ} (hx : x∈Icc 0 D) (hw : w∈Icc 0 D) : dist x w ≤ D := by
  rw [Real.dist_eq,abs_le]; constructor <;> linarith [hx.1,hx.2,hw.1,hw.2]

theorem clip_variational {D : ℝ} (hD : 0≤D) (v : ℝ) {y : ℝ} (hy : y∈Icc 0 D) :
    (v-clip D v)*(y-clip D v)≤0 := by
  rcases le_total v 0 with h|h
  · rw [clip,max_eq_right h,min_eq_left hD]; simpa using mul_nonpos_of_nonpos_of_nonneg h hy.1
  · rcases le_total v D with h'|h'
    · rw [clip_id ⟨h,h'⟩]; simp
    · rw [clip,max_eq_left h,min_eq_right h']; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') (sub_nonpos.mpr hy.2)

noncomputable abbrev regularizedAffine (g x η y : ℝ) := g*y+(y-x)^2/(2*η)
theorem prox_strong {D : ℝ} (hD : 0≤D) {η : ℝ} (hη : 0<η) (g x : ℝ) {y : ℝ} (hy : y∈Icc 0 D) :
    regularizedAffine g x η (clip D (x-η*g)) + (y-clip D (x-η*g))^2/(2*η) ≤ regularizedAffine g x η y := by
  let w := clip D (x-η*g)
  have hv : (x-η*g-w)*(y-w)≤0 := clip_variational hD _ hy
  change g*w+(w-x)^2/(2*η)+(y-w)^2/(2*η) ≤ g*y+(y-x)^2/(2*η)
  field_simp; nlinarith only [hv]
theorem prox_argmin {D : ℝ} (hD : 0≤D) {η : ℝ} (hη : 0<η) (g x : ℝ) :
    IsMinOn (regularizedAffine g x η) (Icc 0 D) (clip D (x-η*g)) := by
  apply isMinOn_iff.mpr
  intro y hy
  have h := prox_strong hD hη g x hy
  linarith only [h,div_nonneg (sq_nonneg (y-clip D (x-η*g))) (by positivity : 0≤2*η)]
theorem prox_unique {D : ℝ} (hD : 0≤D) {η : ℝ} (hη : 0<η) (g x : ℝ) {y : ℝ}
    (hy : y∈Icc 0 D) (hm : IsMinOn (regularizedAffine g x η) (Icc 0 D) y) : y=clip D (x-η*g) := by
  have h := prox_strong hD hη g x hy
  have ht := (isMinOn_iff.mp hm) (clip D (x-η*g)) (clip_mem hD _)
  have he : (y-clip D (x-η*g))^2/(2*η) ≤ 0 := by linarith only [h,ht]
  have hs := (div_le_iff₀ (by positivity : 0<2*η)).mp he
  have hs' : (y-clip D (x-η*g))^2≤0 := by simpa using hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hs'.antisymm (sq_nonneg _)))

namespace Schedule
variable {U : Type*} [MeasurableSpace U] {n : ℕ} {D G : ℝ} (a : Schedule U n D)
/-- Any measurable terminal output of exact sample proximal updates satisfies
the affine-rule interface. Step zero has the usual stay-put convention. -/
noncomputable def exactRule (hD : 0≤D) (ν : Measure U) (W : ℕ → U × (Fin n → Bool) → ℝ)
    (hW : Measurable (W n)) (hi : ∀ q : Bias, ∀ᵐ y ∂ν.prod (iid q n), W 0 y=(a.start y.1).val)
    (hupd : ∀ q : Bias, ∀ᵐ y ∂ν.prod (iid q n), ∀ i : Fin n,
      W i.val y ∈ Icc 0 D ∧ W (i.val+1) y ∈ Icc 0 D ∧
      ((a.η y.1 i:ℝ)=0 → W (i.val+1) y=W i.val y) ∧
      (0<(a.η y.1 i:ℝ) → IsMinOn (regularizedAffine (-G*Signs.sign (y.2 i)) (W i.val y) (a.η y.1 i)) (Icc 0 D) (W (i.val+1) y))) :
    a.Rule ν G where
  W := W
  terminal_meas := hW
  initial := hi
  update q := by
    filter_upwards [hupd q] with y hy
    intro i
    obtain ⟨h₀,h₁,hZ,hP⟩ := hy i
    rcases eq_or_lt_of_le (show (0:ℝ)≤(a.η y.1 i:ℝ) from (a.η y.1 i).2) with he|hp
    · rw [hZ he.symm,← he,zero_mul,sub_zero,clip_id h₀]
    · exact prox_unique hD hp _ _ h₁ (hP hp)
end Schedule

/-- The inequality in the source is recorded verbatim (strict in probability,
closed in loss); the additional quantile clause uses exactly the same witness. -/
def Misses {U : Type*} [MeasurableSpace U] {n : ℕ} {D G : ℝ} {ν : Measure U} {a : Schedule U n D}
    (R : a.Rule ν G) (q : Bias) (c L δ : ℝ) : Prop :=
  let bound := c*D*G*Real.sqrt (L*Real.log (Real.exp 1/δ)/n)
  δ < (ν.prod (iid q n)).real {y | bound≤R.gap q y} ∧
  bound ≤ SmallStep.upperQuantile (ν.prod (iid q n)) (R.gap q) δ

theorem public_transfer {U : Type*} [MeasurableSpace U] {n : ℕ} {D G : ℝ} {ν : Measure U}
    [IsProbabilityMeasure ν] {a : Schedule U n D} (R : a.Rule ν G) (hD : 0<D) (hG : 0<G)
    (q : Bias) {L δ : ℝ} (hd : 0<δ) (hh : δ < (ν.prod (iid q n)).real {y | rate n L δ ≤
      excessRisk (Icc 0 1) (signLaw q) (sampleLoss 1) ((a.normalized G hD hG.le).output n y)}) :
    Misses R q (1/4096) L δ := by
  have h := Rule_transfer R hD hG q hd.le hh
  unfold Misses
  convert h using 1 <;> simp only [rate,show (1/4096:ℝ)*D*G=D*G*(1/4096) by ring,mul_assoc]

theorem all_schedules :
    ∃ (c : ℝ) (n₀ : ℕ), 0<c ∧ ∀ n≥n₀, ∀ (D G : ℝ), 0<D → 0<G →
      ∀ (U : Type u) [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
        (a : Schedule U n D) (R : a.Rule ν G),
      ∃ (q : Bias) (δ : ℝ), |q.val|≤1/4 ∧ 0<δ ∧ δ≤1/16 ∧ Misses R q c (Real.log n) δ := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp eventually_horizon
  refine ⟨1/4096,n₀,by norm_num,?_⟩
  intro n hn D G hD hG U _ ν _ a R
  obtain ⟨q,δ,hq,hd,hδ,hh⟩ := (a.normalized G hD hG.le).normalized_all (h₀ n hn) ν
  exact ⟨q,δ,hq,hd,hδ,public_transfer R hD hG q hd hh⟩

theorem polyconfidence :
    ∃ (c : ℝ) (n₀ : ℕ), 0<c ∧ ∀ n≥n₀, ∀ (D G : ℝ), 0<D → 0<G →
      ∀ (U : Type u) [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
        (a : Schedule U n D) (R : a.Rule ν G),
      ∃ (q : Bias) (δ : ℝ), |q.val|≤1/4 ∧ 0<δ ∧ 1/(n:ℝ)≤δ ∧ δ≤1/16 ∧ Misses R q c (Real.log (Real.log n)) δ := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp eventually_horizon
  refine ⟨1/4096,n₀,by norm_num,?_⟩
  intro n hn D G hD hG U _ ν _ a R
  obtain ⟨q,δ,hq,hd,hmin,hδ,hh⟩ := (a.normalized G hD hG.le).normalized_poly (h₀ n hn) ν
  exact ⟨q,δ,hq,hd,hmin,hδ,public_transfer R hD hG q hd hh⟩
end LastIterate.Schedules
