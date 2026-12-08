module
public import LastIterate.Cross.NumericalTravel
public import LastIterate.Localization.MeanRoom

/-! Scalar conditions in the expectation-crossing proof. The parameters
are selected in two stages: (U,R,alpha,b) before the energy estimate and
then a universal lower-endpoint multiplier after its coefficient M. -/
@[expose] public section
namespace LastIterate.Refinement
open Real Cross LastIterate.Localization
noncomputable def refineLog (d : ℕ) : ℝ := log (exp 1*d)
noncomputable def refineSpacing (L : ℝ) (d : ℕ) : ℝ := L/(20*d+1)
noncomputable def refineRow (R U : ℝ) (d : ℕ) : ℕ := ⌈R*(d+U*refineLog d)⌉₊
noncomputable def refineFailure (Q r : ℕ) (u c C : ℝ) : ℝ :=
  C*(r+1)*exp (-u)+C*exp (-c*r)+(2+log (span Q r)/log 2)*exp (-u)+exp (-u)

structure SamplingRoom (Q : ℕ) (c C U R B : ℝ) : Prop where
  moment : 2≤U
  coefficient : 1≤R
  room : ∀ d : ℕ,0<d →
    let u := U*refineLog d
    let r := refineRow R U d
    2≤u ∧ 0<r ∧ C*(d+20*d+2)≤(r:ℝ) ∧ (r:ℝ)≤B*d ∧ log (span Q r)≤B*d ∧
    refineFailure Q r u c C≤1/(100000*(20*d+1))

structure LevelRoom (d : ℕ) (C γ M A L U α b : ℝ) : Prop where
  room :
    let u := U*refineLog d
    let h := refineSpacing L d
    let v := α*h
    let z := b*h/sqrt u
    10^15*(1+A^2)≤L ∧ 10^12*(1+sqrt d)≤z ∧ 16*z≤L ∧ 2+h/8≤L/2 ∧
      2+v+h/8≤h/2 ∧ C*(v+u)/γ≤h/8 ∧ 2+v+h/8+C*u≤h ∧ M*u≤v/12 ∧
      exp 1*10^12*(1+log 4+6*log (1+L)+u+sqrt u*z)≤v/12 ∧
      2/L+M*u/h≤1/(4*sqrt d) ∧ M*dimPenalty d/L≤1/100 ∧ 2≤u

end LastIterate.Refinement
