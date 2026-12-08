module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant

/-! # The maximal-determinant basis in the proof of `sign:products` -/
public section
namespace LastIterate.Signs

open Set Metric Module

/-- Auerbach's finite-dimensional basis, in precisely the two inequalities
needed for the expected normalized-envelope argument. The proof maximizes
the absolute determinant of a tuple in the closed unit ball and replaces
one column by an arbitrary unit-ball vector. No positive dimension is needed. -/
theorem exists_auerbach_basis (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ b : Module.Basis (Fin (finrank ℝ V)) ℝ V,
      (∀ i, ‖b i‖ ≤ 1) ∧ ∀ (x : V) i, |b.repr x i| ≤ ‖x‖ := by
  classical
  let ι := Fin (finrank ℝ V)
  let e : Module.Basis ι ℝ V := Module.finBasis ℝ V
  let K : Set (ι → V) := univ.pi (fun _ ↦ closedBall (0:V) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ ↦ isCompact_closedBall _ _)
  let c (i : ι) := (1 + ‖e i‖)⁻¹
  let a (i : ι) := c i • e i
  have hc (i : ι) : 0 < c i := by dsimp [c]; positivity
  have ha : a ∈ K := by
    intro i _
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hc i).le]
    change (1+‖e i‖)⁻¹ * ‖e i‖ ≤ 1
    rw [← div_eq_inv_mul]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have haD : 0 < |e.det a| := by
    change 0 < |e.det (fun i ↦ c i • e i)|
    rw [e.det.map_smul_univ, e.det_self, smul_eq_mul, mul_one]
    exact abs_pos.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (hc i).ne'))
  have hmat : Continuous (fun w : ι → V ↦ e.toMatrix w) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  have hcont : Continuous (fun w : ι → V ↦ |e.det w|) := hmat.matrix_det.abs
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn ⟨a, ha⟩ hcont.continuousOn
  have hwpos : 0 < |e.det w| := haD.trans_le (isMaxOn_iff.mp hmax a ha)
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hwpos))
  let b := Module.Basis.mk hli hsp.ge
  have hunit (x : V) (hx : ‖x‖ ≤ 1) (i : ι) : |b.repr x i| ≤ 1 := by
    have hmem : Function.update w i x ∈ K := by
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa using hx
      · simpa only [Function.update_of_ne hji] using hw j hj
    have hcoord := congrArg (fun L : V →ₗ[ℝ] ℝ ↦ L x) (e.det_smul_mk_coord_eq_det_update hli hsp.ge i)
    change e.det w * b.repr x i = e.det (Function.update w i x) at hcoord
    have hle := isMaxOn_iff.mp hmax _ hmem
    rw [← hcoord, abs_mul] at hle
    exact (mul_le_mul_iff_right₀ hwpos).mp (by simpa using hle)
  refine ⟨b, (fun i ↦ by simpa [b] using hw i (mem_univ i)), ?_⟩
  intro x i
  by_cases hx : x = 0
  · simp [hx]
  · have hp := norm_pos_iff.mpr hx
    have hnorm : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hh := hunit (‖x‖⁻¹ • x) hnorm i
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← div_eq_inv_mul, abs_div, abs_of_nonneg hp.le] at hh
    exact (div_le_one hp).mp hh

end LastIterate.Signs
