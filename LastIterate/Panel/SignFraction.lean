module

public import LastIterate.Panel.LocalConditionalSigns

/-! # The fraction furnished by the sign theorem cannot exceed one -/
public section
namespace LastIterate.Signs
open MeasureTheory ProbabilityTheory Set Real LastIterate.Panel
open scoped BigOperators
universe u

theorem OneSidedSignConclusions.gamma_le_one {c C γ : ℝ} {Q : ℕ}
    (h : OneSidedSignConclusions.{u} c C γ Q) (hc : 0<c) (hQ : 0<Q) : γ≤1 := by
  classical
  obtain ⟨r,hr⟩ := exists_nat_gt (max C 0)
  have hr₀ : 0<(r:ℝ) := (le_max_right ..).trans_lt hr
  let a (i:Fin r) := Q^i.val
  let N := ∑ i,a i
  let Z := ULift.{u} Unit
  let : MeasurableSpace Z := ⊤
  let μ := Measure.dirac (⟨()⟩ : Z)
  let Y (_ : Unit) (_ : Z) : RowVector 0 := 0
  let k (_:Unit) := a
  have hk : GeometricSchedule Q 1 a := by
    intro i
    have hpos : 0<(Q:ℝ)^i.val := pow_pos (Nat.cast_pos.mpr hQ) _
    simp only [a,Nat.cast_pow,one_mul,mul_one,le_refl,true_and]
    linarith
  have hsec := panelSignFailure_section (μ:=μ) (k:=k) (Y:=Y) (N:=N)
    h (by exact measurable_const) () (B:=0) (fun _ ↦ by simp [Y]) (by simp [Y]) le_rfl hk
    (fun i ↦ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i))
    (by simpa using ((le_max_left ..).trans hr.le))
  by_contra! hγ
  have he : Prod.mk () ⁻¹' panelSignFailure μ Y k N (γ*r) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    refine ⟨0,?_⟩
    rw [weakPassCount_eq_card]
    calc _ ≤ ((Finset.univ : Finset (Fin r)).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..))
         _ < γ*r := by simpa using mul_lt_mul_of_pos_right hγ hr₀
  rw [he,probReal_univ] at hsec
  exact (not_lt_of_ge hsec) (exp_lt_one_iff.mpr (by nlinarith only [mul_pos hc hr₀]))

end LastIterate.Signs
