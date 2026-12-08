module
public import LastIterate.Moments.Appended
import Mathlib.Algebra.BigOperators.Intervals

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Moments.Trajectory
open MeasureTheory Set Filter
open scoped BigOperators
variable {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z}
    [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {L : Z → ℝ}
    {η M : ℝ} {n : ℕ} {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : Fin n → Ω → Z}
variable (r : Trajectory P μ H loss L η n x₀ seed W z) (l : SampleObjective H μ loss L)
include r l

theorem suffix_comparison (hη : 0<η) (hM : (∫ z,L z^2 ∂μ)≤M^2)
    {s : ℕ} (hs : s≤n) {U : Ω → H} (hU : Measurable[r.history s] U)
    (hd : Integrable (fun ω ↦ ‖(W s ω:E)-U ω‖^2) P) :
    (∑ t ∈ Finset.Ico s (n+1), ((∫ ω,populationRisk μ loss (W t ω) ∂P)-
      (∫ ω,populationRisk μ loss (U ω) ∂P))) ≤
      energy P (W s) U/(2*η)+((n-s+1:ℕ):ℝ)*η*M^2/2 := by
  let e (t : ℕ) := (∫ ω,populationRisk μ loss (W t ω) ∂P)-(∫ ω,populationRisk μ loss (U ω) ∂P)
  let v (t : ℕ) := energy P (W t) U
  have hm := hU.mono (r.hist_le s) le_rfl
  have hx := r.state_L2 l hη s hs
  have hdu : MemLp (fun ω ↦ (W s ω:E)-U ω) 2 P := (memLp_two_iff_integrable_sq_norm
    (((measurable_subtype_coe.comp (r.meas hs)).sub (measurable_subtype_coe.comp hm)).aestronglyMeasurable)).mpr hd
  have hu : MemLp (fun ω ↦ (U ω:E)) 2 P := (hx.sub hdu).ae_eq (.of_forall (fun ω ↦ by
    change (W s ω:E)-((W s ω:E)-U ω)=(U ω:E); abel))
  have hsum : (∑ t ∈ Finset.Ico s n,2*η*e t) ≤ ∑ t ∈ Finset.Ico s n,(v t-v (t+1)+η^2*M^2) :=
    Finset.sum_le_sum fun t ht ↦ r.expected_step l hη hM ⟨t,(Finset.mem_Ico.mp ht).2⟩
      (hU.mono (r.hist_mono (Finset.mem_Ico.mp ht).1) le_rfl) hu
  have htel : (∑ t ∈ Finset.Ico s n,(v t-v (t+1))) = v s-v n := by
    simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun t ↦ -v t) hs
  rw [← Finset.mul_sum,Finset.sum_add_distrib,htel,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at hsum
  have hterm := r.appended_comparison l hη hM hm hu
  have hnon : 0≤energy (P.prod μ) (r.extended l hη (n+1)) (U ∘ Prod.fst) :=
    integral_nonneg (fun _ ↦ sq_nonneg _)
  change 2*η*e n≤v n-_+_ at hterm
  change (∑ t ∈ Finset.Ico s (n+1),e t)≤v s/(2*η)+_
  rw [Finset.sum_Ico_succ_top hs,Nat.cast_add_one]
  field_simp
  nlinarith only [hsum,hterm,hnon]

end LastIterate.Moments.Trajectory
