module
public import LastIterate.Main
public import LastIterate.Manuscript.BoundedAux
public import LastIterate.Excursion
public import LastIterate.Levels.OuterData
public import LastIterate.Forecast.Checkpoint
public import LastIterate.Forecast.Midcut
public import LastIterate.Forecast.Cut
public import LastIterate.Signs.Growth
public import LastIterate.Signs.Win
public import LastIterate.Cross.BadStarts
public import LastIterate.Manuscript.TailStart
public import LastIterate.Cross.SplitBudget
public import LastIterate.Cross.ProtocolControl
public import LastIterate.Cross.SuccessfulPath
public import LastIterate.Cross.Numerical
public import LastIterate.Refined.StoppedEnergyStatement
public import LastIterate.Refined.Cell
public import LastIterate.Refined.ChargePath
public import LastIterate.Manuscript.EnvelopeRow
public import LastIterate.BoundaryExample
public import LastIterate.Applications.Hinge
public import LastIterate.Spectral.Preliminary
public import LastIterate.Refinement.SignedDrift
public import LastIterate.Spectral.DriftSum
public import LastIterate.Manuscript.NonnegativeMinimax
public import LastIterate.Manuscript.ConstantMain
public import LastIterate.Manuscript.ExplicitOrbit
public import LastIterate.Manuscript.ExplicitSigns
public import LastIterate.Manuscript.ExplicitTailStart
public import LastIterate.Manuscript.ExplicitTailComparison
public import LastIterate.Manuscript.ExplicitCharge
public import LastIterate.Manuscript.ExplicitBoundaryDrift

/-! Named counterparts for newly boxed auxiliary lemmas. Existing proofs
are reused, not repeated as axioms. The compound lemmas are imported
from the Explicit* modules: each has a written public type with shared
parameters and actual proofs of the clauses together.
The names mirror the new TeX labels. -/
public section
namespace LastIterate.Manuscript
open Set MeasureTheory Real Signs
open Normalization LastIterate.Localization
universe u v

theorem aux_excursion : type_of% (@FiniteSampleRun.trajectory_excursion) :=
  @FiniteSampleRun.trajectory_excursion

theorem aux_checkpoint : type_of% (@forecast_checkpoint) := @forecast_checkpoint

theorem aux_tail_geometry : type_of% (@Cross.successful_path) := @Cross.successful_path

theorem aux_expect_budget : type_of% (@Refined.actual_stopped_energy) := @Refined.actual_stopped_energy

theorem aux_envelope_grid : type_of% (@Refinement.multi_grid_energy) := @Refinement.multi_grid_energy

/-- The current generalized theorem subsumes the distinct-date case by
the actual exact embedding; the former larger bound remains a separate
supplementary declaration. -/
theorem refine_energy_complete : type_of% (@Refinement.multi_energy_stopped_tight) :=
  @Refinement.multi_energy_stopped_tight

theorem aux_envelope_row : type_of% (@Refinement.envelope_row_on_cell) := @Refinement.envelope_row_on_cell

theorem aux_envelope_pairs : type_of% (@Refinement.multi_grid_pairs) := @Refinement.multi_grid_pairs

theorem aux_statistical_lower {d n : ℕ} {D G : ℝ}
    (hd : 0<d) (hn : 0<n) (hD : 0<D) (hG : 0<G)
    (A : AffineMinimax.FullLearner d n D G) :
    ENNReal.ofReal (D*G/(32*sqrt n))≤AffineMinimax.worstExpected (D:=D) (G:=G) A ∧
    ∀ δ : ℝ,0<δ → δ≤1/8 →
      ENNReal.ofReal (D*G*min 1 (sqrt (log (exp 1/δ)/n))/8)≤
        AffineMinimax.worstQuantile (D:=D) (G:=G) A δ :=
  AffineMinimax.per_learner_statistical_lower hd hn hD hG A

theorem aux_hinge_statistical_lower : type_of% (@Applications.hinge_matching_lower) :=
  @Applications.hinge_matching_lower

theorem aux_envelope_entry : type_of% (@Spectral.preliminary) := @Spectral.preliminary

end LastIterate.Manuscript
