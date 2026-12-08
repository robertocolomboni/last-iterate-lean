module
public import LastIterate.Main
public import LastIterate.Lower.SharpFixed
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.WorstCase
theorem sharp {d : ℕ} (hd : 0<d) : ∃ K : ℝ,0<K ∧ FixedSharp d (1/40) K := by
  obtain ⟨C,hC,he⟩ := last_iterate_expected.{0,0}
  exact sharp_from_expected hC he d hd
end LastIterate.WorstCase
