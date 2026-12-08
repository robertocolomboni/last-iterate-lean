module
public import LastIterate.Scalar.LevelDrift

/-! Backward iteration from the upper endpoint. Index 0 is the latest
observation, index 1 the preceding one. No irreducibility, contraction
or continuity from below of the random maps is assumed. -/
@[expose] public section
namespace LastIterate.Scalar.Backward
open Set MeasureTheory Filter
open scoped Topology
variable {a b : ℝ} {Z : Type*}

def tail (z : ℕ → Z) (i : ℕ) := z (i+1)
def stage (T : Ivl a b → Z → Ivl a b) (top : Ivl a b) : ℕ → (ℕ → Z) → Ivl a b
  | 0,_ => top
  | n+1,z => T (stage T top n (tail z)) (z 0)

theorem stage_antitone {T : Ivl a b → Z → Ivl a b} {top : Ivl a b} (htop : ∀ x,x≤top)
    (hm : ∀ z, Monotone (fun x ↦ T x z)) (z : ℕ → Z) :
    Antitone (fun n ↦ stage T top n z) := by
  apply antitone_nat_of_succ_le; intro n
  induction n generalizing z with
  | zero => exact htop _
  | succ n ih => exact hm _ (ih (tail z))

theorem stage_bdd (T : Ivl a b → Z → Ivl a b) (top : Ivl a b) (z : ℕ → Z) :
    BddBelow (range (fun n ↦ (stage T top n z:ℝ))) := ⟨a,by rintro _ ⟨n,rfl⟩; exact (stage T top n z).2.1⟩

noncomputable def limit (T : Ivl a b → Z → Ivl a b) (top : Ivl a b) (z : ℕ → Z) : Ivl a b :=
  ⟨⨅ n, (stage T top n z:ℝ), le_ciInf (fun n ↦ (stage T top n z).2.1),
    (ciInf_le (stage_bdd T top z) 0).trans top.2.2⟩

theorem limit_le (T : Ivl a b → Z → Ivl a b) (top : Ivl a b) (z : ℕ → Z) (n : ℕ) :
    limit T top z ≤ stage T top n z := ciInf_le (stage_bdd T top z) n

theorem floor_le {T : Ivl a b → Z → Ivl a b} {top p : Ivl a b} (ht : p≤top) (hp : ∀ x z,p≤T x z)
    (z : ℕ → Z) : p≤limit T top z := by
  change (p:ℝ) ≤ ⨅ n, (stage T top n z:ℝ)
  apply le_ciInf; intro n
  cases n with
  | zero => exact ht
  | succ n => exact hp _ _

theorem converges {T : Ivl a b → Z → Ivl a b} {top : Ivl a b} (htop : ∀ x,x≤top)
    (hm : ∀ z, Monotone (fun x ↦ T x z)) (z : ℕ → Z) :
    Tendsto (fun n ↦ stage T top n z) atTop (𝓝 (limit T top z)) :=
  tendsto_subtype_rng.mpr (tendsto_atTop_ciInf (fun _ _ h ↦ show (_:ℝ)≤_ from stage_antitone htop hm z h)
    (stage_bdd T top z))

variable [MeasurableSpace Z]
theorem stage_meas {T : Ivl a b → Z → Ivl a b} (ht : Measurable (fun q : Ivl a b × Z ↦ T q.1 q.2))
    (top : Ivl a b) (n : ℕ) : Measurable (stage T top n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ht.comp ((ih.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (i+1))).prodMk (measurable_pi_apply 0))

theorem limit_meas {T : Ivl a b → Z → Ivl a b} (ht : Measurable (fun q : Ivl a b × Z ↦ T q.1 q.2))
    (top : Ivl a b) : Measurable (limit T top) :=
  (Measurable.iInf (fun n ↦ measurable_subtype_coe.comp (stage_meas ht top n))).subtype_mk

variable {μ : Measure Z} {loss : ℝ → Z → ℝ} {L : Z → ℝ}
theorem shift (l : MomentLoss a b μ loss L) (η : ℝ) (p top : Ivl a b) (htop : ∀ x,x≤top) (z : ℕ → Z) :
    limit (l.map η p) top z = l.map η p (limit (l.map η p) top (tail z)) (z 0) := by
  let T := l.map η p
  have hc := converges htop (l.map_monotone η p)
  have h1 : Tendsto (fun n : ℕ ↦ (stage T top (n+1) z:ℝ)) atTop (𝓝 (limit T top z:ℝ)) :=
    (continuous_subtype_val.tendsto _).comp ((hc z).comp (tendsto_add_atTop_nat 1))
  have h2 := upper_from_above p (limit T top (tail z)) (slice (l.lip (z 0)).continuousOn)
    (η*L (z 0)) η (fun n ↦ stage T top n (tail z)) (limit_le T top (tail z)) (hc (tail z))
  exact Subtype.ext (tendsto_nhds_unique h1 h2)

end LastIterate.Scalar.Backward
