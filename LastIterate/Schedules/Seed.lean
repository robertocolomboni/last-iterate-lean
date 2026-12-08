module
public import LastIterate.Schedules.Auxiliary
import all LastIterate.Schedules.Coupling
import all LastIterate.Schedules.Walk
import all LastIterate.Lower.AffineTesting

/-! The normalized, data-independent prescription and its true experiment.
All biases share the same maps of the seed; their only effect is on the signs.
The law of the seed may correlate the initialization with all the step sizes. -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory AffineTesting
open scoped BigOperators
variable {U : Type*} [MeasurableSpace U] {n : ℕ}

structure Prescription (U : Type*) [MeasurableSpace U] where
  x : U → ℝ
  γ : U → ℕ → ℝ
  x_meas : Measurable x
  γ_meas : ∀ i, Measurable (fun u ↦ γ u i)
  x_mem : ∀ u, x u ∈ Icc 0 1
  γ_mem : ∀ u i, γ u i ∈ Icc 0 1

namespace Prescription
variable (p : Prescription U)

noncomputable abbrev output (n : ℕ) (y : U × (Fin n → Bool)) := terminal (p.x y.1) (p.γ y.1) y.2
theorem output_mem (y : U × (Fin n → Bool)) : p.output n y ∈ Icc 0 1 :=
  walk_mem (p.x_mem _) _ _ _
theorem output_meas (n : ℕ) : Measurable (p.output n) := by
  suffices h : ∀ t, Measurable (fun y : U × (Fin n → Bool) ↦ walk 1 (p.x y.1) (p.γ y.1) (readSign y.2) t) from h n
  intro t
  induction t with
  | zero => exact p.x_meas.comp measurable_fst
  | succ i ih =>
    have hz : Measurable (fun y : U × (Fin n → Bool) ↦ Signs.sign (readSign y.2 i)) :=
      (measurable_of_finite (fun z : Fin n → Bool ↦ Signs.sign (readSign z i))).comp measurable_snd
    have hγ : Measurable (fun y : U × (Fin n → Bool) ↦ p.γ y.1 i) := (p.γ_meas i).comp measurable_fst
    exact ((ih.add (hγ.mul hz)).max measurable_const).min measurable_const

noncomputable abbrev smallSeeds (n : ℕ) (s : ℝ) := (active p.γ n s)ᶜ
theorem active_meas (n : ℕ) (s : ℝ) : MeasurableSet (active p.γ n s) :=
  measurableSet_le measurable_const (tail_meas p.γ p.γ_meas n 0)

end Prescription

noncomputable abbrev side (b : Bool) (w : ℝ) := if b then w else 1-w
noncomputable abbrev orient (b : Bool) (r : Bias) := if b then r else AffineTesting.flip r
theorem side_mem (b : Bool) {w : ℝ} (h : w∈Icc (0:ℝ) 1) : side b w ∈ Icc 0 1 := by
  cases b <;> simp only [side,Bool.false_eq_true,↓reduceIte]
  · exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · exact h
theorem side_meas (b : Bool) : Measurable (side b) := by
  cases b
  · exact measurable_const.sub measurable_id
  · exact measurable_id

theorem unit_integrable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (h : ∀ x,f x ∈ Icc 0 1) : Integrable f ν :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (h x).1] using (h x).2)

namespace Prescription
variable (p : Prescription U)

noncomputable abbrev meanSide (n : ℕ) (b : Bool) (r : Bias) (u : U) :=
  ∫ z,side b (p.output n (u,z)) ∂iid r n
theorem mean_meas (n : ℕ) (b : Bool) (r : Bias) : Measurable (p.meanSide n b r) :=
  (((side_meas b).comp (p.output_meas n)).stronglyMeasurable.integral_prod_right' (ν:=iid r n)).measurable
theorem mean_mem (n : ℕ) (b : Bool) (r : Bias) (u : U) : p.meanSide n b r u ∈ Icc 0 1 := by
  constructor
  · exact integral_nonneg fun z ↦ (side_mem b (p.output_mem (u,z))).1
  · exact (integral_mono (μ:=iid r n) Integrable.of_finite (integrable_const (1:ℝ))
      (fun z ↦ (side_mem b (p.output_mem (u,z))).2)).trans_eq (by simp)
theorem mean_flip (n : ℕ) (r : Bias) (u : U) : p.meanSide n false r u = 1-p.meanSide n true r u := by
  change (∫ z,1-p.output n (u,z) ∂iid r n) = _
  rw [integral_sub (integrable_const _) Integrable.of_finite]; simp [meanSide,side]
theorem mean_cost (n : ℕ) {s : ℝ} (b : Bool) (r : Bias) (hr : 0≤r.val) {u : U} (hu : u∈p.smallSeeds n s) :
    p.meanSide n b fair u - p.meanSide n b (orient b r) u ≤ r.val*s := by
  have hsum : (∑ i : Fin n,p.γ u i.val) ≤ s := by
    rw [Fin.sum_univ_eq_sum_range (p.γ u)]
    have hlt : tail (p.γ u) n 0 < s := lt_of_not_ge hu
    rw [Finset.range_eq_Ico]; exact hlt.le
  have h (q : Bias) (hq : |fair.val-q.val|=r.val) :
      |p.meanSide n true fair u-p.meanSide n true q u| ≤ r.val*s := by
    have hh := expected_distance (p.x_mem u) (p.γ u) (fun i ↦ (p.γ_mem u i).1) fair q n
    rw [hq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hsum hr)
  cases b
  · rw [mean_flip,mean_flip]; simp only [orient,Bool.false_eq_true,↓reduceIte]
    have hh := (abs_le.mp (h (AffineTesting.flip r) (by simp [fair,AffineTesting.flip,abs_of_nonneg hr]))).1
    linarith only [hh]
  · apply (le_abs_self _).trans
    exact h r (by simp [fair,abs_of_nonneg hr])

end Prescription
end LastIterate.Schedules
