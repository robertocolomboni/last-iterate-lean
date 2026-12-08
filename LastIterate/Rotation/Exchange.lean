module

public import LastIterate.Rotation.RandomUpdate
import Mathlib.Tactic.Linarith

/-! # Cyclic exchangeability for the observed last-sample loss -/
public section
namespace LastIterate.Rotation
open Set Filter MeasureTheory Finset
open scoped BigOperators
variable {n : ℕ} [NeZero n]

theorem backward_shift {E : Type*} (P : Fin n → E → E) (i j : Fin n) (k : ℕ) (x : E) :
    backward (fun h ↦ P (i+h)) j k x = backward P (i+j) k x := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [backward,ih,add_assoc]

variable {Z : Type*} [MeasurableSpace Z] {H : Set ℝ} {μ : Measure Z}
variable {loss : ℝ → Z → ℝ} {L : Z → ℝ}

/-- An arbitrary permutation of a true finite iid product preserves its law. -/
theorem permute_iid [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] (e : ι≃ι) :
    MeasurePreserving (fun z : ι → Z ↦ fun j ↦ z (e j)) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : ι ↦ Z) (fun _ ↦ μ) e.symm
  convert! h using 1
  funext z j
  simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]

namespace SampleLoss
variable (l : SampleLoss H μ loss L) {η : ℝ} (hη : 0<η)

/-- The current experiment is indexed backwards: its coordinate i is
the *last* sample in the rotation starting at i. -/
@[expose] noncomputable def rotated (w : H) (i : Fin n) (k : ℕ) (z : Fin n → Z) : H :=
  backward (fun j x ↦ l.update η hη x (z j)) i k w

theorem rotated_coe (w : H) (i : Fin n) (k : ℕ) (z : Fin n → Z) :
    (l.rotated hη w i k z : ℝ)=backward (fun j ↦ (l.objective (z j)).prox η hη) i k w := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change (l.objective (z i)).prox η hη (l.rotated hη w (i+1) k z) = _
    rw [ih]; rfl

theorem rotated_meas (w : H) (i : Fin n) (k : ℕ) : Measurable (l.rotated hη w i k) := by
  induction k generalizing i with
  | zero => exact measurable_const
  | succ k ih => exact (l.update_measurable hη).comp ((ih (i+1)).prodMk (measurable_pi_apply i))

variable [IsProbabilityMeasure μ]

/-- Square integrability of the displacement follows by summing actual
single-step displacements; no bound on H or on raw sample losses. -/
theorem rotated_dist_L2 (w u : H) (i : Fin n) (k : ℕ) :
    MemLp (fun z ↦ |(l.rotated hη w i k z:ℝ)-u|) 2 (Scalar.Chain.law μ n) := by
  induction k generalizing i with
  | zero => exact memLp_const (μ := Scalar.Chain.law μ n) |w.val-u.val|
  | succ k ih =>
    have hi := l.second.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
    apply ((hi.const_mul η).add (ih (i+1))).mono'
      (((measurable_subtype_coe.comp (l.rotated_meas hη w i (k+1))).sub_const u.val).norm.aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    simp only [Real.norm_eq_abs,abs_abs]
    let v := l.rotated hη w (i+1) k z
    change |(l.update η hη v (z i):ℝ)-u| ≤ η*L (z i)+|v.val-u|
    exact (abs_sub_le ..).trans (add_le_add_left (l.update_move hη v (z i)) _)

@[expose] noncomputable def observed (w u : H) (i : Fin n) (z : Fin n → Z) :=
  loss (l.rotated hη w i n z) (z i) - loss u (z i)

omit [IsProbabilityMeasure μ] in
theorem observed_meas (w u : H) (i : Fin n) : Measurable (l.observed hη w u i) :=
  (l.joint.comp ((l.rotated_meas hη w i n).prodMk (measurable_pi_apply i))).sub
    (l.joint.comp (measurable_const.prodMk (measurable_pi_apply i)))

theorem observed_integrable (w u : H) (i : Fin n) : Integrable (l.observed hη w u i) (Scalar.Chain.law μ n) := by
  have hi := l.second.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
  exact (hi.integrable_mul (l.rotated_dist_L2 hη w u i n)).mono' (l.observed_meas hη w u i).aestronglyMeasurable
    (.of_forall (fun z ↦ l.gap_bound _ u (z i)))

theorem observed_same_mean (w u : H) (i : Fin n) :
    (∫ z,l.observed hη w u i z ∂Scalar.Chain.law μ n)=∫ z,l.observed hη w u 0 z ∂Scalar.Chain.law μ n := by
  let S (z : Fin n → Z) := fun j ↦ z (i+j)
  have hS : MeasurePreserving S (Scalar.Chain.law μ n) (Scalar.Chain.law μ n) := permute_iid (Equiv.addLeft i)
  have he (z : Fin n → Z) : l.observed hη w u i z=l.observed hη w u 0 (S z) := by
    have ht := backward_shift (fun (j : Fin n) (x : H) ↦ l.update η hη x (z j)) i 0 n w
    simp only [add_zero] at ht
    simp only [observed,rotated,S,ht,add_zero]
  simp_rw [he]
  rw [← hS.map_eq]
  conv_lhs => rw [hS.map_eq]
  exact (integral_map hS.measurable.aemeasurable (l.observed_meas hη w u 0).aestronglyMeasurable).symm

theorem observed_bound (w u : H) :
    (∫ z,l.observed hη w u (0 : Fin n) z ∂Scalar.Chain.law μ n) ≤ |w.val-u.val|^2/(2*n*η) := by
  have hp (z : Fin n → Z) := scalar_cyclic_loss (fun i ↦ l.objective (z i)) hη w.2 u.2
  have hI := (integrable_finsetSum (univ : Finset (Fin n)) (fun i _ ↦ l.observed_integrable hη w u i)).div_const (n:ℝ)
  have h := integral_mono hI (integrable_const (|w.val-u.val|^2/(2*n*η))) (fun z ↦ by
    simpa only [observed,rotated_coe] using hp z)
  rw [integral_div,integral_finsetSum univ (fun i _ ↦ l.observed_integrable hη w u i)] at h
  simp_rw [fun i ↦ l.observed_same_mean hη w u i] at h
  simpa [nsmul_eq_mul,NeZero.ne n] using h

end SampleLoss
end LastIterate.Rotation
