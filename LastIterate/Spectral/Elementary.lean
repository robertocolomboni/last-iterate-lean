module
public import LastIterate.Spectral.DriftSum
public import LastIterate.Spectral.Harmonic
/-! Elementary harmonic bound with small logarithmic span; the signed
form is left available to pay the later A_j entry charge. -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement
open scoped BigOperators Classical

theorem descending_weights {k h : ℕ} (hk : h<k) (η : ℝ) :
    (∑ i∈range h,η/(2*(((k-i:ℕ):ℝ)-1)))=(η/2)*harm (k-h) h := by
  rw [harm,mul_sum]
  rw [← sum_range_reflect (fun i ↦ η/2*(1/(((k-h:ℕ):ℝ)+i))) h]
  apply sum_congr rfl; intro i hi
  have hi' := mem_range.mp hi
  have eq : k-i=(k-h)+(h-1-i)+1 := by omega
  have e' : ((k-i:ℕ):ℝ)-1=((k-h:ℕ):ℝ)+(h-1-i:ℕ) := by rw [eq]; push_cast; ring
  rw [e']; simp only [div_eq_mul_inv,mul_inv_rev]; ring

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem elementary_segment (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s h k : ℕ} (hk : h<k) (hs : s+h≤n) :
    ∀ᵐ w ∂P,P[value o η W (s+h) (k-h) | run.filtration s] w-value o η W s k w ≤ η*log ((k:ℝ)/(k-h:ℕ)) := by
  let c i := η/(2*(((k-i:ℕ):ℝ)-1))
  have hnn i : (0:Ω → ℝ)≤ᵐ[P] P[severity o η W (s+i) (k-i) | run.filtration s] := by
    apply condExp_nonneg; apply Eventually.of_forall; intro w
    dsimp [severity]; positivity
  filter_upwards [signed_segment run p o hη hk hs,ae_all_iff.mpr hnn] with w hw hall
  have hh := sum_le_sum (s:=range h) (fun i (hi : i∈range h) ↦ show c i*(1-P[severity o η W (s+i) (k-i) | run.filtration s] w)≤c i by
    have hpos : (1:ℝ)<(k-i:ℕ) := by exact_mod_cast (show 1<k-i by have := mem_range.mp hi; omega)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 (hall i)) (by dsimp [c];positivity : 0≤c i))
  have hl := harm_bounds (show 0<k-h by omega) h
  have he : ((k-h:ℕ):ℝ)+h=k := by exact_mod_cast (Nat.sub_add_cancel hk.le)
  dsimp only [c] at hh
  rw [descending_weights hk η] at hh
  refine hw.trans (hh.trans ?_)
  apply (mul_le_mul_of_nonneg_left hl.2.1 (by positivity : 0≤η/2)).trans_eq
  rw [he]; ring
end LastIterate.Spectral
