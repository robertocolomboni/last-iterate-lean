import LastIterate

/-! Audit-only checks. The type comparisons run in both directions,
including the coefficient comparison for the generalized energy statement.
These examples are not premises used in the project proofs. -/
open Real LastIterate LastIterate.Refinement

example : type_of% (@LastIterate.Manuscript.aux_expect_budget) :=
  @LastIterate.Refined.actual_stopped_energy
example : type_of% (@LastIterate.Refined.actual_stopped_energy) :=
  @LastIterate.Manuscript.aux_expect_budget

example : type_of% (@LastIterate.Manuscript.aux_statistical_lower) :=
  @LastIterate.AffineMinimax.per_learner_statistical_lower
example : type_of% (@LastIterate.AffineMinimax.per_learner_statistical_lower) :=
  @LastIterate.Manuscript.aux_statistical_lower

example : type_of% (@LastIterate.Manuscript.aux_envelope_pairs) :=
  @LastIterate.Refinement.multi_grid_pairs
example : type_of% (@LastIterate.Refinement.multi_grid_pairs) :=
  @LastIterate.Manuscript.aux_envelope_pairs

example (w : ℝ) : gridRatio w = max 2 ⌈w^(1/8:ℝ)⌉₊ := rfl
example (A K L : ℝ) :
    energyConstant A K L = 5000*(max 1 A)^2*energyFactor (max 1 A) K L := rfl

-- Compare the energy coefficient in the paper with a coarser valid bound.
example (A K L : ℝ) (hK : 0≤K) (hL : 0≤L) :
    energyConstant A K L ≤ 5000*(max 1 A)^3*energyFactor 1 K L := by
  let a := max 1 A
  let b := discardFactor L + (162+800*(81+13*K))
  let c := 2*sqrt (2*(162+1000*(81+13*K)))
  have ha : 1≤a := le_max_left ..
  have hb : 0≤b := by dsimp [b,discardFactor]; positivity
  have hc : 0≤c := by dsimp [c]; positivity
  have hfac : energyFactor a K L≤a*energyFactor 1 K L := by
    dsimp only [energyFactor]
    change 8*sqrt (max 1 L)*a+b+c≤a*(8*sqrt (max 1 L)*1+b+c)
    nlinarith only [mul_le_mul_of_nonneg_right ha hb,mul_le_mul_of_nonneg_right ha hc]
  change 5000*a^2*energyFactor a K L≤5000*a^3*energyFactor 1 K L
  refine (mul_le_mul_of_nonneg_left hfac (by positivity)).trans_eq ?_
  ring
