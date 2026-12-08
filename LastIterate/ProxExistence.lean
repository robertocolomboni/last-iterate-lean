module

public import LastIterate.ProximalOrbit
public import LastIterate.PopulationRisk
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# Existence and uniqueness of constrained proximal updates

The lower cone in `model` controls the objective even when the model is
not Lipschitz or continuous. Compactness of closed balls gives attainment
in a proper space. The three-point/support inequality from the preceding
modules gives uniqueness and firm nonexpansiveness. We then construct the
canonical map and orbit of a Lipschitz convex objective on a closed domain.
This is a pointwise result, not a measurable selection of a random model.
-/

public section

namespace LastIterate

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Set E} {F : E → ℝ} {η : ℝ}

/-- Exact constrained proximal optimality, including feasibility. -/
@[expose] def IsExactProx (H : Set E) (F : E → ℝ) (η : ℝ) (p x : E) : Prop :=
  x ∈ H ∧ IsMinOn (fun v ↦ F v + ‖v - p‖ ^ 2 / (2 * η)) H x

section Coercivity
omit [InnerProductSpace ℝ E]

/-- Coercivity on the domain, stated in explicit threshold form (including
when the domain is unbounded or has empty interior). -/
theorem prox_coercive_of_lower_cone {p : E} {A G : ℝ} (hη : 0 < η)
    (hcone : ∀ v ∈ H, A - G * ‖v - p‖ ≤ F v) (b : ℝ) :
    ∃ R : ℝ, ∀ v ∈ H, R ≤ ‖v - p‖ → b ≤ F v + ‖v - p‖^2 / (2 * η) := by
  refine ⟨b - A + η * (G + 1)^2 / 2, ?_⟩
  intro v hv hr
  have ht : (G + 1) * ‖v - p‖ - η * (G + 1)^2 / 2 ≤ ‖v - p‖^2 / (2 * η) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg (‖v - p‖ - η * (G + 1))]
  linarith only [ht, hcone v hv, hr]

/-- Attainment needs lower semicontinuity and coercivity but not convexity
or a minimizer of the unpenalized model. -/
theorem exists_exactProx_of_lower_cone [ProperSpace E] {p : E} {A G : ℝ}
    (hη : 0 < η) (hne : H.Nonempty) (hclosed : IsClosed H)
    (hlsc : LowerSemicontinuousOn F H) (hcone : ∀ v ∈ H, A - G * ‖v - p‖ ≤ F v) :
    ∃ x, IsExactProx H F η p x := by
  let Q (v : E) := F v + ‖v - p‖^2 / (2 * η)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨s, hs⟩ := prox_coercive_of_lower_cone hη hcone (Q a)
  let r := max ‖a - p‖ s
  let K := closedBall p r ∩ H
  have haK : a ∈ K := ⟨by simp [r, mem_closedBall, dist_eq_norm], ha⟩
  have hcK : IsCompact K := (isCompact_closedBall p r).inter_right hclosed
  have hqcont : Continuous (fun v : E ↦ ‖v - p‖^2 / (2 * η)) := by fun_prop
  have hq : LowerSemicontinuousOn Q K := (hlsc.mono inter_subset_right).add
    hqcont.continuousOn.lowerSemicontinuousOn
  obtain ⟨x, hx, hm⟩ := hq.exists_isMinOn ⟨a, haK⟩ hcK
  refine ⟨x, hx.2, isMinOn_iff.mpr (fun v hv ↦ ?_)⟩
  by_cases hball : v ∈ closedBall p r
  · exact isMinOn_iff.mp hm v ⟨hball, hv⟩
  · have hr : r < ‖v - p‖ := by simpa [mem_closedBall, dist_eq_norm] using hball
    exact (isMinOn_iff.mp hm a haK).trans (hs v hv ((le_max_right _ _).trans hr.le))

end Coercivity

theorem IsExactProx.support {p x : E} (h : IsExactProx H F η p x)
    (hη : 0 < η) (hc : ConvexOn ℝ H F) : RelativeSupport H F x (η⁻¹ • (p - x)) :=
  exact_prox_support hη h.1 hc h.2

/-- Firm nonexpansiveness at any two inputs and any exact proximal choices. -/
theorem IsExactProx.firm {p q x y : E} (hx : IsExactProx H F η p x)
    (hy : IsExactProx H F η q y) (hη : 0 < η) (hc : ConvexOn ℝ H F) :
    ‖x - y‖^2 ≤ ⟪p - q, x - y⟫ := by
  have h₁ := hx.support hη hc y hy.1
  have h₂ := hy.support hη hc x hx.1
  rw [real_inner_smul_left, show y - x = -(x - y) by abel, inner_neg_right] at h₁
  rw [real_inner_smul_left] at h₂
  have hmono : 0 ≤ η⁻¹ * (⟪p - x, x - y⟫ - ⟪q - y, x - y⟫) := by linarith only [h₁, h₂]
  have hinter := nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hη)
  rw [← inner_sub_left, show p - x - (q - y) = p - q - (x - y) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hinter
  exact sub_nonneg.mp hinter

/-- The stronger squared-distance inequality controls both the image and
the residual; this is also the energy estimate used in stability arguments. -/
theorem IsExactProx.firm_squared {p q x y : E} (hx : IsExactProx H F η p x)
    (hy : IsExactProx H F η q y) (hη : 0 < η) (hc : ConvexOn ℝ H F) :
    ‖x - y‖^2 + ‖(p - x) - (q - y)‖^2 ≤ ‖p - q‖^2 := by
  rw [show p - x - (q - y) = p - q - (x - y) by abel, norm_sub_sq_real (p - q) (x - y)]
  linarith only [hx.firm hy hη hc]

theorem IsExactProx.unique {p x y : E} (hx : IsExactProx H F η p x)
    (hy : IsExactProx H F η p y) (hη : 0 < η) (hc : ConvexOn ℝ H F) : x = y := by
  have hh := prox_support_contraction hη hx.1 hy.1 (hx.support hη hc) (hy.support hη hc)
  exact sub_eq_zero.mp (by simpa using hh)

theorem existsUnique_exactProx_of_lower_cone [ProperSpace E] {p : E} {A G : ℝ}
    (hη : 0 < η) (hne : H.Nonempty) (hclosed : IsClosed H) (hc : ConvexOn ℝ H F)
    (hlsc : LowerSemicontinuousOn F H) (hcone : ∀ v ∈ H, A - G * ‖v - p‖ ≤ F v) :
    ∃! x, IsExactProx H F η p x := by
  obtain ⟨x, hx⟩ := exists_exactProx_of_lower_cone hη hne hclosed hlsc hcone
  exact ⟨x, hx, fun _ hy ↦ hy.unique hx hη hc⟩

/-- The actual pointwise update in (update)/(model), from precisely the lower
cone and l.s.c. convex model given there, not a preselected minimizer. -/
theorem existsUnique_modelStep [ProperSpace E] {p : E} {G : ℝ} {model loss : E → ℝ}
    (hη : 0 < η) (hp : p ∈ H) (hclosed : IsClosed H) (hc : ConvexOn ℝ H model)
    (hlsc : LowerSemicontinuousOn model H)
    (hb : ∀ v ∈ H, loss p - G * ‖v - p‖ ≤ model v ∧ model v ≤ loss v) :
    ∃! x, ProximalModelStep H η G p x model loss := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_exactProx_of_lower_cone hη ⟨p, hp⟩ hclosed hc hlsc
    (fun v hv ↦ (hb v hv).1)
  exact ⟨x, ⟨hp, hx.1, hc, hx.2, hb⟩, fun y hy ↦ huniq y ⟨hy.next_mem, hy.minimizes⟩⟩

/-- Ordinary convex Lipschitz objective on a nonempty closed domain. It
need not attain its *unregularized* infimum. -/
structure ProxObjective (H : Set E) (F : E → ℝ) : Prop where
  nonempty : H.Nonempty
  closed : IsClosed H
  convex : ConvexOn ℝ H F
  lipschitz : ∃ G : NNReal, LipschitzOnWith G F H

/-- The integral population objective in the manuscript supplies all the
canonical-map prerequisites from the assumptions on sample losses. -/
theorem PopulationLossOn.proxObjective {Z : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    {μ : MeasureTheory.Measure Z} [MeasureTheory.IsProbabilityMeasure μ]
    {loss : E → Z → ℝ} {G : ℝ} (p : PopulationLossOn H μ loss G)
    (hG : 0 ≤ G) (hc : Convex ℝ H) (hclosed : IsClosed H) :
    ProxObjective H (populationRisk μ loss) := by
  obtain ⟨a, ha, _⟩ := p.anchor
  exact ⟨⟨a, ha⟩, hclosed, p.convexOn hc, G.toNNReal, p.lipschitzOnWith hG⟩

namespace ProxObjective

variable [ProperSpace E]

theorem existsUnique_prox (h : ProxObjective H F) (hη : 0 < η) (p : E) :
    ∃! x, IsExactProx H F η p x := by
  obtain ⟨G, hlip⟩ := h.lipschitz
  obtain ⟨a, ha⟩ := h.nonempty
  apply existsUnique_exactProx_of_lower_cone (A := F a - G * ‖a - p‖) (G := G) hη
    h.nonempty h.closed h.convex hlip.continuousOn.lowerSemicontinuousOn
  intro v hv
  have hs := (le_abs_self _).trans (hlip.norm_sub_le ha hv)
  have ht := norm_sub_le_norm_sub_add_norm_sub a p v
  rw [norm_sub_rev p v] at ht
  have hg := mul_le_mul_of_nonneg_left ht G.coe_nonneg
  linarith only [hs, hg]

/-- Canonical single-valued proximal map, defined at every ambient input. -/
noncomputable def prox (h : ProxObjective H F) (η : ℝ) (hη : 0 < η) (p : E) : E :=
  (h.existsUnique_prox hη p).exists.choose

theorem prox_spec (h : ProxObjective H F) (hη : 0 < η) (p : E) :
    IsExactProx H F η p (h.prox η hη p) := (h.existsUnique_prox hη p).exists.choose_spec

theorem prox_firm (h : ProxObjective H F) (hη : 0 < η) (p q : E) :
    ‖h.prox η hη p - h.prox η hη q‖^2 ≤ ⟪p - q, h.prox η hη p - h.prox η hη q⟫ :=
  (h.prox_spec hη p).firm (h.prox_spec hη q) hη h.convex

theorem prox_support (h : ProxObjective H F) (hη : 0 < η) (p : E) :
    RelativeSupport H F (h.prox η hη p) (η⁻¹ • (p - h.prox η hη p)) :=
  (h.prox_spec hη p).support hη h.convex

theorem prox_and_residual_lipschitz (h : ProxObjective H F) (hη : 0 < η) :
    LipschitzWith 1 (h.prox η hη) ∧ LipschitzWith 1 (fun p ↦ p - h.prox η hη p) := by
  have hh (p q : E) := (h.prox_spec hη p).firm_squared (h.prox_spec hη q) hη h.convex
  constructor <;> apply lipschitzWith_iff_dist_le_mul.mpr <;> intro p q <;>
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] <;>
    nlinarith only [hh p q, norm_nonneg (p - q), sq_nonneg ‖h.prox η hη p - h.prox η hη q‖,
      sq_nonneg ‖(p - h.prox η hη p) - (q - h.prox η hη q)‖]

/-- Iterates of the canonically constructed map. -/
@[expose] noncomputable def orbit (h : ProxObjective H F) (η : ℝ) (hη : 0 < η) (p : E) : ℕ → E
  | 0 => p
  | i + 1 => h.prox η hη (h.orbit η hη p i)

@[simp] theorem orbit_zero (h : ProxObjective H F) (hη : 0 < η) (p : E) :
    h.orbit η hη p 0 = p := rfl

theorem orbit_succ (h : ProxObjective H F) (hη : 0 < η) (p : E) (i : ℕ) :
    h.orbit η hη p (i + 1) = h.prox η hη (h.orbit η hη p i) := rfl

theorem orbit_run (h : ProxObjective H F) (hη : 0 < η) {p : E} (hp : p ∈ H) (k : ℕ) :
    ExactProximalRun H F (h.orbit η hη p) η k := by
  refine ⟨h.convex, ?_, fun i _ ↦ (h.prox_spec hη (h.orbit η hη p i)).2⟩
  intro i _
  cases i with
  | zero => exact hp
  | succ i => exact (h.prox_spec hη (h.orbit η hη p i)).1

/-- The two actual canonical orbits stay no farther apart than their initial
points, by nonexpansiveness at each step. -/
theorem orbit_contraction (h : ProxObjective H F) (hη : 0 < η) (p q : E) (i : ℕ) :
    ‖h.orbit η hη p i - h.orbit η hη q i‖ ≤ ‖p - q‖ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hs := (h.prox_and_residual_lipschitz hη).1.norm_sub_le (h.orbit η hη p i) (h.orbit η hη q i)
    exact (by simpa only [NNReal.coe_one, one_mul, orbit_succ] using hs :
      ‖h.orbit η hη p (i+1) - h.orbit η hη q (i+1)‖ ≤ _).trans ih

/-- The first displacement from a supported point is at most `eta * norm g`.
Successive displacements decrease, so summing the steps gives the bound for
the entire orbit starting there. -/
theorem orbit_from_initial_support (h : ProxObjective H F) (hη : 0 < η)
    {y g : E} (hy : y ∈ H) (hg : RelativeSupport H F y g) (i : ℕ) :
    ‖h.orbit η hη y i - y‖ ≤ (i : ℝ) * (η * ‖g‖) := by
  have hs : RelativeSupport H F y (η⁻¹ • ((y + η • g) - y)) := by
    simpa [smul_smul, hη.ne'] using hg
  have hfirst : ‖h.orbit η hη y 1 - h.orbit η hη y 0‖ ≤ η * ‖g‖ := by
    have hle := prox_support_contraction hη (h.prox_spec hη y).1 hy (h.prox_support hη y) hs
    rw [norm_sub_rev y (y + η • g), add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη.le] at hle
    exact hle
  induction i with
  | zero => simp
  | succ i ih =>
    have hlen := (h.orbit_run hη hy (i+1)).step_lengths_antitone hη (Nat.zero_le i) (Nat.lt_succ_self i)
    have ht := norm_sub_le_norm_sub_add_norm_sub (h.orbit η hη y (i+1)) (h.orbit η hη y i) y
    rw [Nat.cast_succ]
    linarith only [ht, ih, hlen.trans hfirst]

/-- The manuscript's orbit lemma with all proximal points constructed, not
assumed. The two trajectories from `p` and from its long proximal point
give the initial displacement bound, followed by the manuscript midpoint proof. -/
theorem orbit_est (h : ProxObjective H F) (hη : 0 < η) {p : E} (hp : p ∈ H) {k : ℕ} (hk : 0 < k) :
    let w := h.orbit η hη p
    let y := h.prox ((k : ℝ) * η) (mul_pos (Nat.cast_pos.mpr hk) hη) p
    (∀ i ≤ k, ‖w i - p‖ ≤ 3 * ‖p - y‖) ∧ ‖w k - w (k - 1)‖ ≤ 3 * ‖p - y‖ / k ∧
      supportSlope H F (w k) ≤ 3 * ‖p - y‖ / ((k : ℝ) * η) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hκη := mul_pos hk' hη
  let y := h.prox ((k : ℝ) * η) hκη p
  have hy : IsExactProx H F ((k : ℝ) * η) p y := h.prox_spec hκη p
  apply (h.orbit_run hη hp k).orbit_est_of_long_prox_motion hη hk hy.1 hy.2
  intro i hi
  let g := ((k : ℝ) * η)⁻¹ • (p - y)
  have hg : RelativeSupport H F y g := hy.support hκη h.convex
  have hmove := h.orbit_from_initial_support hη hy.1 hg i
  have hcap := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ k)
    (mul_nonneg hη.le (norm_nonneg g))
  have hcancel : (k : ℝ) * (η * ‖g‖) = ‖p - y‖ := by
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκη.le)]
    field_simp
  have hpair := h.orbit_contraction hη p y i
  have htri := norm_sub_le_norm_sub_add_norm_sub (h.orbit η hη p i) (h.orbit η hη y i) y
  change ‖h.orbit η hη p i - y‖ ≤ 2 * ‖p-y‖
  linarith only [hmove, hcap, hcancel, hpair, htri]

end ProxObjective

end LastIterate
