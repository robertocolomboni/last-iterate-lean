module

public import LastIterate.PopulationRisk
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/

public section
namespace LastIterate.BoundaryExample
open Set MeasureTheory

def H : Set ℝ := Icc (-1) 1
noncomputable def law : Measure Unit := Measure.dirac ()
def loss (v : ℝ) (_ : Unit) : ℝ := v
noncomputable def model (k : ℕ) (x v : ℝ) : ℝ :=
  if x = -1 then -1 - (k : ℝ) * (v + 1) else v
noncomputable def state (k t : ℕ) : ℝ := -((t % (k+1) : ℕ) : ℝ) / k
noncomputable def objective (k : ℕ) (x v : ℝ) : ℝ :=
  model k x v + ‖v-x‖^2 / (2 * (1 / (k : ℝ)))

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem model_measurable (k : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ model k p.1 p.2) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
  · fun_prop
  · exact measurable_snd

theorem model_continuous (k : ℕ) (x : ℝ) : Continuous (model k x) := by
  change Continuous (fun v : ℝ ↦ if x = -1 then -1 - (k : ℝ) * (v + 1) else v)
  by_cases hx : x = -1
  · simp only [hx, ↓reduceIte]
    fun_prop
  · simp only [hx, ↓reduceIte]
    exact continuous_id

theorem loss_data : PopulationLossOn H law loss 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact measurable_subtype_coe.comp measurable_fst
  · intro z
    exact ⟨convex_Icc _ _, fun x _ y _ a b _ _ _ ↦ le_rfl⟩
  · intro x _ y _ z
    simp [loss, Real.norm_eq_abs]
  · exact ⟨0, by norm_num [H], integrable_zero _ _ _⟩

theorem population (x : ℝ) : populationRisk law loss x = x := by
  simp [populationRisk, law, loss]

theorem excess (x : ℝ) : excessRisk H law loss x = x + 1 := by
  have hmin : IsMinOn (populationRisk law loss) H (-1) := by
    apply isMinOn_iff.mpr
    intro y hy
    simpa only [population] using (show (-1 : ℝ) ≤ y from hy.1)
  rw [excessRisk, optimalRisk_eq_of_min (by norm_num [H] : (-1 : ℝ) ∈ H) hmin, population, population]
  ring

theorem model_convex (k : ℕ) (x : ℝ) : ConvexOn ℝ H (model k x) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro y _ z _ a b _ _ hab
  by_cases hx : x = -1
  · simp only [model, hx, ↓reduceIte, smul_eq_mul]
    linear_combination (1 + (k : ℝ)) * hab
  · simp [model, hx]

theorem model_touches (k : ℕ) (x : ℝ) : model k x x = loss x () := by
  by_cases hx : x = -1 <;> simp [model, loss, hx]

theorem model_minorizes (k : ℕ) (x : ℝ) {v : ℝ} (hv : v ∈ H) :
    model k x v ≤ loss v () := by
  by_cases hx : x = -1
  · have hv' : 0 ≤ v + 1 := by linarith only [hv.1]
    simp only [model, hx, ↓reduceIte, loss]
    linarith only [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) hv', hv']
  · simp [model, loss, hx]

theorem lower_model_fails {k : ℕ} (hk : 2 ≤ k) :
    ¬ (∀ v ∈ H, loss (-1) () - 1 * ‖v - (-1)‖ ≤ model k (-1) v) := by
  intro h
  have hh := h 0 (by norm_num [H])
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  norm_num [model, loss] at hh
  linarith

private theorem mod_succ (k t : ℕ) :
    (t+1) % (k+1) = if t % (k+1) = k then 0 else t % (k+1) + 1 := by
  have hlt : t % (k+1) < k+1 := Nat.mod_lt t (by omega)
  rw [Nat.add_mod]
  by_cases hk0 : k = 0
  · simp [hk0, Nat.mod_one]
  have hone : 1 % (k+1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hone]
  split_ifs with hb
  · simp [hb]
  · exact Nat.mod_eq_of_lt (by omega)

theorem state_feasible {k : ℕ} (hk : 2 ≤ k) (t : ℕ) : state k t ∈ H := by
  have hpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hle : ((t % (k+1) : ℕ) : ℝ) ≤ k := by
    exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt t (Nat.succ_pos k)))
  constructor
  · exact (le_div_iff₀ hpos).mpr (by linarith)
  · exact (div_le_iff₀ hpos).mpr (by linarith only [Nat.cast_nonneg (t % (k+1)) (α := ℝ), hpos])

theorem state_zero (k : ℕ) : state k 0 = 0 := by simp [state]

theorem state_period (k t : ℕ) : state k (t + (k+1)) = state k t := by
  simp [state]

theorem no_earlier_return {k t : ℕ} (hk : 2 ≤ k) (ht : 0 < t) (ht' : t < k+1) :
    state k t ≠ state k 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [state, Nat.mod_eq_of_lt ht', ht.ne', hk0]

theorem objective_gap {k : ℕ} (hk : 2 ≤ k) (t : ℕ) (v : ℝ) :
    objective k (state k t) v - objective k (state k t) (state k (t+1)) =
      (k : ℝ)/2 * (v - state k (t+1))^2 := by
  have hpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  by_cases hb : t % (k+1) = k
  · have hx : state k t = -1 := by simp [state, hb, hpos.ne']
    have hy : state k (t+1) = 0 := by simp [state, mod_succ, hb]
    rw [hx,hy]
    simp [objective, model, Real.norm_eq_abs, sq_abs]
    field_simp [hpos.ne']
    ring
  · have hx : state k t ≠ -1 := by
      intro he
      have hv := (div_eq_iff hpos.ne').mp he
      apply hb
      exact_mod_cast (show ((t % (k+1) : ℕ) : ℝ) = k by linarith only [hv])
    have hy : state k (t+1) = state k t - 1/(k : ℝ) := by
      simp only [state, mod_succ, hb, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    rw [hy]
    simp only [objective, model, hx, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    field_simp [hpos.ne']
    ring

theorem step_minimizes {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    IsMinOn (objective k (state k t)) H (state k (t+1)) := by
  apply isMinOn_iff.mpr
  intro v _
  have h := objective_gap hk t v
  have hnon : 0 ≤ (k : ℝ) / 2 * (v-state k (t+1))^2 := by positivity
  linarith only [h, hnon]

theorem unique_step {k : ℕ} (hk : 2 ≤ k) (t : ℕ) {v : ℝ} (hv : v ∈ H) :
    IsMinOn (objective k (state k t)) H v ↔ v = state k (t+1) := by
  constructor
  · intro hm
    have h₁ := isMinOn_iff.mp hm _ (state_feasible hk (t+1))
    have h₂ := isMinOn_iff.mp (step_minimizes hk t) _ hv
    have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hz := objective_gap hk t v
    rw [le_antisymm h₁ h₂, sub_self] at hz
    have hcoeff : (k : ℝ)/2 ≠ 0 := by positivity
    have hsq := (mul_eq_zero.mp hz.symm).resolve_left hcoeff
    nlinarith only [hsq]
  · rintro rfl
    exact step_minimizes hk t

private theorem square_residue {k : ℕ} (hk : 2 ≤ k) : k^2 % (k+1) = 1 := by
  have hid : k^2 = 1 + (k+1)*(k-1) := by
    cases k with
    | zero => omega
    | succ j => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; ring
  rw [hid]
  simpa using (Nat.mod_eq_of_lt (show 1 < k+1 by omega))

theorem terminal_excess {k : ℕ} (hk : 2 ≤ k) :
    excessRisk H law loss (state k (k^2)) = 1 - 1/(k : ℝ) := by
  rw [excess, state, square_residue hk, Nat.cast_one]
  ring

theorem expected_terminal_excess {k : ℕ} (hk : 2 ≤ k) :
    (∫ _ : Unit, excessRisk H law loss (state k (k^2)) ∂law) = 1 - 1/(k : ℝ) := by
  simp [terminal_excess hk]

theorem canonical_step {k : ℕ} : 1 / (k : ℝ) = 1 / Real.sqrt ((k^2 : ℕ) : ℝ) := by
  simp [Real.sqrt_sq (Nat.cast_nonneg k)]

/-- Even C/sqrt(n) at fixed D=G=1 is violated by some horizon-dependent
choice of the (time-independent) touching affine model rule. -/
theorem no_uniform_rate (C : ℝ) : ∃ k : ℕ, 2 ≤ k ∧
    C / Real.sqrt ((k^2 : ℕ) : ℝ) < excessRisk H law loss (state k (k^2)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (C+1) 2)
  have ht : (2 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hk₂ : 2 ≤ k := by exact_mod_cast ht.le
  have hp : (0 : ℝ) < k := by linarith
  refine ⟨k, hk₂, ?_⟩
  rw [terminal_excess hk₂]
  simp only [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)]
  have hlarge := lt_of_le_of_lt (le_max_left _ _) hk
  field_simp [hp]
  linarith

end LastIterate.BoundaryExample
