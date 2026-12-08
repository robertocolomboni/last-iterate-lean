module
public import LastIterate.BoundaryExample
public import LastIterate.Spectral.Elementary

/-! Explicit compound endpoints for the concrete boundary experiment
and the signed drift on a single finite window. -/
public section
namespace LastIterate.Manuscript
open Set Filter MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators
section Boundary
open BoundaryExample

/-- Aux. boundary example: all model and update assertions concern the
same deterministic experiment and the same k. The terminal rate failure
is a consequence of this family, not of a separate abstract recursion. -/
theorem aux_boundary_example :
    PopulationLossOn BoundaryExample.H BoundaryExample.law BoundaryExample.loss 1 ∧
    (∀ k : ℕ, 2≤k →
      BoundaryExample.state k 0=0 ∧
      (∀ x∈BoundaryExample.H,
        Continuous (BoundaryExample.model k x) ∧
        ConvexOn ℝ BoundaryExample.H (BoundaryExample.model k x) ∧
        BoundaryExample.model k x x=BoundaryExample.loss x () ∧
        ∀ v∈BoundaryExample.H, BoundaryExample.model k x v≤BoundaryExample.loss v ()) ∧
      (∀ t : ℕ, BoundaryExample.state k t∈BoundaryExample.H ∧
        ∀ y∈BoundaryExample.H,
          IsMinOn (BoundaryExample.objective k (BoundaryExample.state k t)) BoundaryExample.H y ↔
          y=BoundaryExample.state k (t+1)) ∧
      (∀ t : ℕ, BoundaryExample.state k (t+(k+1))=BoundaryExample.state k t) ∧
      (¬ (∀ v∈BoundaryExample.H, BoundaryExample.loss (-1) ()-‖v-(-1:ℝ)‖≤BoundaryExample.model k (-1) v)) ∧
      1/(k:ℝ)=1/sqrt ((k^2:ℕ):ℝ) ∧
      (∫ _ : Unit, excessRisk BoundaryExample.H BoundaryExample.law BoundaryExample.loss
        (BoundaryExample.state k (k^2)) ∂BoundaryExample.law)=1-1/(k:ℝ)) ∧
    ∀ C : ℝ, ∃ k : ℕ, 2≤k ∧ C/sqrt ((k^2:ℕ):ℝ) <
      excessRisk BoundaryExample.H BoundaryExample.law BoundaryExample.loss (BoundaryExample.state k (k^2)) := by
  refine ⟨loss_data,?_,no_uniform_rate⟩
  intro k hk
  refine ⟨state_zero k,?_,?_,state_period k,?_,canonical_step,expected_terminal_excess hk⟩
  · intro x _
    exact ⟨model_continuous k x,model_convex k x,model_touches k x,fun _ hv ↦ model_minorizes k x hv⟩
  · exact fun t ↦ ⟨state_feasible hk t,fun _ hi ↦ unique_step hk t hi⟩
  · simpa only [one_mul] using lower_model_fails hk
end Boundary

open Spectral Refinement
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- Aux. shrinking-envelope drift. All intermediate inequalities,
the stronger signed sum, and the printed consequence hold on one
full-measure event for the identical window. Physical eta-units
are retained (setting eta=1 gives the paper's unit-step coordinates). -/
theorem aux_envelope_drift (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) {s h k : ℕ} (hk : h<k) (hs : s+h≤n) :
    let Y (i : ℕ) := value o η W (s+i) (k-i)
    let A (i : ℕ) := severity o η W (s+i) (k-i)
    ∀ᵐ w ∂P,
      (∀ i : Fin h, P[Y (i.val+1) | run.filtration (s+i.val)] w-Y i.val w ≤
        η*(1-A i.val w)/(2*(((k-i.val:ℕ):ℝ)-1))) ∧
      (P[Y h | run.filtration s] w-Y 0 w ≤
        ∑ i∈range h,(η/(2*((k-i:ℕ)-1:ℝ)))*(1-P[A i | run.filtration s] w)) ∧
      P[Y h | run.filtration s] w-Y 0 w ≤ η*log ((k:ℝ)/(k-h:ℕ)) := by
  intro Y A
  have hloc (i : Fin h) :
      ∀ᵐ w ∂P, P[Y (i.val+1) | run.filtration (s+i.val)] w-Y i.val w ≤
        η*(1-A i.val w)/(2*(((k-i.val:ℕ):ℝ)-1)) := by
    have hv : 1<((k-i.val:ℕ):ℝ) := by exact_mod_cast (show 1<k-i.val by have := i.isLt;omega)
    have hv' : ((k-(i.val+1):ℕ):ℝ)=((k-i.val:ℕ):ℝ)-1 := by
      rw [show (k-i.val)=(k-(i.val+1))+1 by have := i.isLt;omega];push_cast;ring
    have a : 0<η*((k-i.val:ℕ):ℝ) := mul_pos hη (by linarith)
    have b : 0<η*(((k-i.val:ℕ):ℝ)-1) := mul_pos hη (by linarith)
    have he : Y (i.val+1)=fun w ↦ moreau o (η*(((k-i.val:ℕ):ℝ)-1)) b (W ((s+i.val)+1) w) := by
      ext w;simp only [Y,value,envelopeAt,hv',dite_eq_left b,Nat.add_assoc]
    filter_upwards [conditional_signed_drift run p o hη ⟨s+i.val,by have := i.isLt;omega⟩ hv] with w hw
    rw [he]
    change _-envelopeAt o (W (s+i.val) w) (η*((k-i.val:ℕ):ℝ))≤_
    simpa only [envelopeAt,dite_eq_left a,A,severity] using hw
  filter_upwards [ae_all_iff.mpr hloc,signed_segment run p o hη hk hs,
    elementary_segment run p o hη hk hs] with w hw hsum hlog
  exact ⟨hw,by simpa only [Y,A,Nat.add_zero,Nat.sub_zero] using hsum,
    by simpa only [Y,Nat.add_zero,Nat.sub_zero] using hlog⟩

end LastIterate.Manuscript
