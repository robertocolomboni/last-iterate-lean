module
public import LastIterate.Refined.EnvelopeUnits

/-! The parameters of both prox evaluations are explicit, and the displayed minimum
is attained in the original domain. -/
public section
namespace LastIterate.Illustrations
open Set Refinement Refined
theorem physical_lag_units {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ}
    (o : ProxObjective H F) {a η : ℝ} (ha : 0<a) (hη : 0<η) (x : Euc d) :
    η • (scaleObjective o hη).prox a ha (η⁻¹ • x)=o.prox (a*η) (mul_pos ha hη) x ∧
    IsLeast ((fun u ↦ F u+‖x-u‖^2/(2*a*η)) '' H)
      (η*envelopeAt (scaleObjective o hη) (η⁻¹ • x) a) := by
  have ht := mul_pos ha hη
  refine ⟨by rw [rescale_prox o hη ha,smul_smul,mul_inv_cancel₀ hη.ne',one_smul],?_⟩
  rw [rescale_envelope o hη ha,←mul_assoc,mul_inv_cancel₀ hη.ne',one_mul,mul_assoc (2:ℝ) a η]
  refine ⟨⟨o.prox (a*η) ht x,(o.prox_spec ht x).1,?_⟩,?_⟩
  · simp [moreau,o.proxDisplacement_eq ht]
  · rintro _ ⟨u,hu,rfl⟩
    exact moreau_test o ht x hu

end LastIterate.Illustrations
