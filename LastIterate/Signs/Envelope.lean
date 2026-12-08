module

public import LastIterate.Signs.Auerbach
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # A simultaneous envelope for normalized linear projections

The range of the coordinate family in L¹ is the effective normed space
(zero mean absolute projection is quotiented out). Auerbach controls the
coordinates in that norm. Only finitely many a.e. representation identities
are intersected, *before* quantifying over all real directions.
-/
public section
namespace LastIterate.Signs

open MeasureTheory Set Module
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem l1_sum_eval {ι : Type*} [Fintype ι] (d : ι → ℝ) (v : ι → Ω →₁[P] ℝ) :
    ∀ᵐ ω ∂P, ((∑ i, d i • v i : Ω →₁[P] ℝ) ω) = ∑ i, d i * v i ω := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ d i • v i),
    ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul (d i) (v i))] with ω hsum hsmul
  rw [hsum]
  exact Finset.sum_congr rfl (fun i _ ↦ hsmul i)

/-- Let T_i be the integrable coordinates of a random vector. There is ONE
measurable nonnegative envelope of integral <= number of coordinates, bounding
all linear projections by their respective first absolute moments. It also
annihilates all null directions on that same full-measure event. -/
theorem normalized_linear_envelope {ι : Type*} [Fintype ι] (T : ι → Ω → ℝ)
    (hT : ∀ i, Integrable (T i) P) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧ Integrable Z P ∧
        (∫ ω, Z ω ∂P) ≤ Fintype.card ι ∧
        ∀ᵐ ω ∂P, ∀ c : ι → ℝ, |∑ i, c i * T i ω| ≤
          (∫ s, |∑ i, c i * T i s| ∂P) * Z ω := by
  classical
  let g (i : ι) : Ω →₁[P] ℝ := (hT i).toL1 (T i)
  let V := Submodule.span ℝ (Set.range g)
  let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
  let m := finrank ℝ V
  have hm : m ≤ Fintype.card ι := by
    apply (finrank_span_le_card (R := ℝ) (Set.range g)).trans
    simpa only [Set.toFinset_card] using Fintype.card_range_le g
  obtain ⟨b, hnorm, hcoord⟩ := exists_auerbach_basis V
  let B (j : Fin m) : Ω →₁[P] ℝ := b j
  let Z (ω : Ω) := ∑ j, |B j ω|
  have hZ (j : Fin m) : Integrable (fun ω ↦ |B j ω|) P := (L1.integrable_coeFn _).abs
  have hmZ : Measurable Z := Finset.measurable_fun_sum _ (fun j _ ↦
    continuous_abs.measurable.comp (Lp.stronglyMeasurable (B j)).measurable)
  refine ⟨Z, hmZ, (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)),
    integrable_finsetSum _ (fun j _ ↦ hZ j), ?_, ?_⟩
  · change (∫ ω, ∑ j, |B j ω| ∂P) ≤ _
    rw [integral_finsetSum _ (fun j _ ↦ hZ j)]
    have hn (j : Fin m) : (∫ ω, |B j ω| ∂P) ≤ 1 := by
      have hj : ‖B j‖ ≤ 1 := hnorm j
      simpa only [L1.norm_eq_integral_norm, Real.norm_eq_abs] using hj
    have hni := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hn j)
    exact hni.trans (by simpa using (Nat.cast_le.mpr hm : (m : ℝ) ≤ Fintype.card ι))
  · let t (i : ι) : V := ⟨g i, Submodule.subset_span (Set.mem_range_self _)⟩
    let K (i : ι) (j : Fin m) := b.repr (t i) j
    have hrep (i : ι) : g i = ∑ j, K i j • B j := by
      have he := congrArg (fun a : V ↦ (a : Ω →₁[P] ℝ)) (b.sum_repr (t i))
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using he.symm
    have hcoordAe (i : ι) : ∀ᵐ ω ∂P, T i ω = ∑ j, K i j * B j ω := by
      have he : ∀ᵐ ω ∂P, (g i) ω = T i ω := (hT i).coeFn_toL1
      rw [hrep i] at he
      filter_upwards [he, l1_sum_eval (K i) B] with w h1 h2
      exact h1.symm.trans h2
    filter_upwards [ae_all_iff.mpr hcoordAe] with ω hω
    intro c
    let a : V := ∑ i, c i • t i
    have hident : (a : Ω →₁[P] ℝ) = ∑ i, c i • g i := by
      simp [a, t]
    have ha : ‖a‖ = ∫ s, |∑ i, c i * T i s| ∂P := by
      change ‖(a : Ω →₁[P] ℝ)‖ = _
      rw [hident, L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [l1_sum_eval c g, ae_all_iff.mpr (fun i ↦ (hT i).coeFn_toL1)] with s hs ht
      simp only [hs, Real.norm_eq_abs]
      congr 1
      exact Finset.sum_congr rfl (fun i _ ↦ congrArg (c i * ·) (ht i))
    have hk (j : Fin m) : b.repr a j = ∑ i, c i * K i j := by
      change b.coord j (∑ i, c i • t i) = _
      simp [map_sum, K, smul_eq_mul]
    have he : (∑ i, c i*T i ω) = ∑ j, (b.repr a j)*B j ω := by
      simp_rw [hω, Finset.mul_sum, hk, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he, ← ha]
    change _ ≤ ‖a‖ * ∑ j, |B j ω|
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hcoord a j) (abs_nonneg _)

end LastIterate.Signs
