module
public import LastIterate.Exact.HarmonicUnits
/-! Identify the normalized certificate potential with the genuine
Moreau envelope of M + the fixed domain indicator in the original units. -/
@[expose] public section
namespace LastIterate.Exact.EnvelopeData
open Set MeasureTheory Refinement
noncomputable section
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E}
    {μ : Measure Z} [IsProbabilityMeasure μ] {loss : E → Z → ℝ} {G η : ℝ}
variable (P : EnvelopeData H μ loss G) (hη : 0<η) (hc : Convex ℝ H)

include hc in
theorem baseObj : ProxObjective H (populationRisk μ (P.env hη)) :=
  (P.surrogate hη).proxObjective P.bound_nonneg hc P.closed

def psi (k : ℕ) (x : E) := Condat.potential (P.baseObj hη hc) (2*(k:ℝ)*η) x

theorem pot_eq (k : ℕ) (x : E) : P.pot hη hc k x=η*P.psi hη hc k x := by
  cases k with
  | zero => simp [pot,psi,Condat.potential]
  | succ k =>
    let t : ℝ := 2*((k:ℝ)+1)
    have ht : 0<t := by dsimp [t]; positivity
    have hT := mul_pos ht hη
    let o := P.baseObj hη hc
    let q := P.scaledObj hη hc
    change Condat.potential q (2*((k+1:ℕ):ℝ)) x=η*Condat.potential o (2*((k+1:ℕ):ℝ)*η) x
    rw [Nat.cast_succ]
    change Condat.potential q t x=η*Condat.potential o (t*η) x
    rw [Condat.potential,dite_eq_left ht,Condat.potential,dite_eq_left hT]
    have a := moreau_test q ht x (o.prox_spec hT x).1
    have b := moreau_test o hT x (q.prox_spec ht x).1
    have he (v : E) : η*(‖x-v‖^2/(2*(t*η)))=‖x-v‖^2/(2*t) := by field_simp
    apply le_antisymm
    · conv_rhs => unfold moreau
      rw [o.proxDisplacement_eq hT,mul_add,he]; exact a
    · have hb := mul_le_mul_of_nonneg_left b hη.le
      rw [mul_add,he] at hb
      conv_rhs => unfold moreau
      rw [q.proxDisplacement_eq ht]; exact hb

theorem psi_zero (x : E) : P.psi hη hc 0 x=populationRisk μ (P.env hη) x := by simp [psi,Condat.potential]
end
end LastIterate.Exact.EnvelopeData
