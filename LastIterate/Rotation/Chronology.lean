module

public import LastIterate.Rotation.Exchange

/-! # Reverse labels into the chronological order of the manuscript learner -/
public section
namespace LastIterate.Rotation
open Set MeasureTheory Fin.NatCast
variable {E Z : Type*}

theorem backward_eq_run {n : ℕ} [NeZero n] (T : E → Z → E) (z : Fin n → Z) (i : Fin n) (k : ℕ) (w : E) :
    backward (fun j v ↦ T v (z j)) i k w=Scalar.Chain.run T k w
      (fun t ↦ z (i+(t.rev.val : Fin n))) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [backward,Scalar.Chain.run,Fin.rev_last,Fin.val_zero,Fin.natCast_zero,add_zero,ih]
    congr 2
    funext t
    simp only [Fin.rev_castSucc,Fin.val_succ,Nat.cast_succ]
    simp [add_assoc,add_comm (1 : Fin n)]

namespace SampleLoss
variable [MeasurableSpace Z] {H : Set ℝ} {μ : Measure Z} [IsProbabilityMeasure μ]
variable {loss : ℝ → Z → ℝ} {L : Z → ℝ} (l : SampleLoss H μ loss L) {η : ℝ} (hη : 0<η)

@[expose] noncomputable def path (w : H) (n : ℕ) (z : Fin n → Z) :=
  Scalar.Chain.run (l.update η hη) n w z

omit [IsProbabilityMeasure μ] in
theorem path_meas (w : H) (n : ℕ) : Measurable (l.path hη w n) :=
  (Scalar.Chain.run_meas (l.update_measurable hη) n).comp (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure μ] in
theorem path_reverse (w : H) {n : ℕ} [NeZero n] (z : Fin n → Z) :
    l.rotated hη w 0 n (fun j ↦ z j.rev)=l.path hη w n z := by
  simp only [rotated,backward_eq_run,zero_add,Fin.cast_val_eq_self,Fin.rev_rev,path]

theorem path_dist_L2 (w u : H) (n : ℕ) :
    MemLp (fun z ↦ |(l.path hη w n z:ℝ)-u|) 2 (Scalar.Chain.law μ n) := by
  cases n with
  | zero => exact memLp_const (μ := Scalar.Chain.law μ 0) |w.val-u.val|
  | succ n =>
    have h := (l.rotated_dist_L2 hη w u (0 : Fin (n+1)) (n+1)).comp_measurePreserving (permute_iid Fin.revPerm)
    simpa only [Function.comp_def,Fin.revPerm_apply,path_reverse] using h

theorem path_training (w u : H) (n : ℕ) :
    (∫ z,loss (l.path hη w (n+1) z) (z (Fin.last n))-loss u (z (Fin.last n)) ∂Scalar.Chain.law μ (n+1)) ≤
      |w.val-u.val|^2/(2*((n+1:ℕ):ℝ)*η) := by
  let S (z : Fin (n+1) → Z) := fun j : Fin (n+1) ↦ z j.rev
  have hS : MeasurePreserving S (Scalar.Chain.law μ (n+1)) (Scalar.Chain.law μ (n+1)) := permute_iid Fin.revPerm
  have he (z : Fin (n+1) → Z) : l.observed hη w u 0 (S z)=
      loss (l.path hη w (n+1) z) (z (Fin.last n))-loss u (z (Fin.last n)) := by
    simp only [observed,S,path_reverse,Fin.rev_zero]
  simp_rw [← he]
  apply le_trans _ (l.observed_bound (n := n+1) hη w u)
  apply le_of_eq
  conv_rhs => rw [← hS.map_eq]
  exact (integral_map hS.measurable.aemeasurable (l.observed_meas hη w u 0).aestronglyMeasurable).symm

end SampleLoss
end LastIterate.Rotation
