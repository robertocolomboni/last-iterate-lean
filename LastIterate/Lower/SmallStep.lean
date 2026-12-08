module

public import LastIterate.Trajectory
public import LastIterate.PopulationRisk
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/

public section
namespace LastIterate.SmallStep
open Set MeasureTheory ProbabilityTheory

def ray : Set ℝ := Ici 0
noncomputable def slowSlope (n : ℕ) (D G η : ℝ) := min G (D / (2*n*η))
def signedSlope (G : ℝ) (z : Bool) : ℝ := if z then G else -G
def signedLoss (G v : ℝ) (z : Bool) : ℝ := signedSlope G z * v

/-- The distant comparator is finite, specifically chosen after the putative
bad step. This is why a predictable-only comparator condition is not used. -/
theorem ray_force {x y g η G : ℝ} (hx : 0 ≤ x)
    (h : ∀ u ∈ ray, 2*η*(g*x - g*u) ≤ ‖x-u‖^2 - ‖y-u‖^2 + η^2*G^2) :
    x - η*g ≤ y := by
  by_contra! hbad
  let b := y-x+η*g
  have hneg : 0 < -2*b := by dsimp [b]; linarith only [hbad]
  let a := (η^2*G^2+1)/(-2*b)
  have ha : 0 ≤ a := div_nonneg (by positivity) hneg.le
  have hh := h (x+a) (add_nonneg hx ha)
  simp only [Real.norm_eq_abs, sq_abs] at hh
  have hab : a * (-2*b) = η^2*G^2+1 := div_mul_cancel₀ _ (ne_of_gt hneg)
  dsimp only [b] at hab
  nlinarith only [hh, hab, sq_nonneg (y-x)]

theorem forced_gain {n : ℕ} {W g : ℕ → ℝ} {η G : ℝ}
    (hs : HasSteps ray W (fun t u ↦ g t*u) η G n) (hη : 0 ≤ η) (hG : 0 ≤ G)
    {i : ℕ} (hi : i < n) (hw : W i ∈ ray) (hg : g i = -G) :
    W (i+1) = W i + η*G := by
  have hl := ray_force hw (hs i hi)
  rw [hg] at hl
  have hr := hs.motion hη hG hi hw
  rw [Real.norm_eq_abs] at hr
  linarith only [hl, (abs_le.mp hr).2]

theorem slow_witness {n : ℕ} {W : ℕ → ℝ} {D G η : ℝ}
    (hn : 0 < n) (hD : 0 ≤ D) (hη : 0 < η) (hG : 0 ≤ G)
    (hw : ∀ i ≤ n, W i ∈ ray) (hinit : W 0 = D)
    (hs : HasSteps ray W (fun _ u ↦ slowSlope n D G η*u) η G n) :
    min (D*G) (D^2/(n*η)) / 4 ≤ slowSlope n D G η * W n := by
  let a := slowSlope n D G η
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 ≤ a := le_min hG (by positivity)
  have hslow (i : ℕ) (hi : i ≤ n) : D - i*(η*a) ≤ W i := by
    induction i with
    | zero => simp [hinit]
    | succ i ih =>
      have h := ray_force (hw i (by omega)) (hs i (by omega))
      change W i - η*a ≤ W (i+1) at h
      rw [Nat.cast_succ]
      linarith only [ih (by omega), h]
  have hab : a * (2*n*η) ≤ D := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hterminal : D/2 ≤ W n := by nlinarith only [hslow n le_rfl, hab]
  apply le_trans _ (mul_le_mul_of_nonneg_left hterminal ha)
  show min (D*G) (D^2/(n*η)) / 4 ≤ min G (D/(2*n*η)) * (D/2)
  rcases le_total G (D/(2*n*η)) with h | h
  · rw [min_eq_left h]
    nlinarith only [min_le_left (D*G) (D^2/(n*η)), mul_nonneg hD hG]
  · rw [min_eq_right h]
    calc
      _ ≤ (D^2/(n*η))/4 := by gcongr; exact min_le_right _ _
      _ = _ := by ring

theorem forced_suffix {n s k : ℕ} {W : ℕ → ℝ} {z : ℕ → Bool} {η G : ℝ}
    (hs : HasSteps ray W (fun t u ↦ signedLoss G u (z t)) η G n)
    (hη : 0 ≤ η) (hG : 0 ≤ G) (hw : ∀ i ≤ n, W i ∈ ray) (hk : s+k ≤ n)
    (hall : ∀ j < k, z (s+j) = false) :
    W (s+k) = W s + k*(η*G) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgain := forced_gain (g := fun t ↦ signedSlope G (z t)) hs hη hG
      (i := s+k) (by omega) (hw _ (by omega)) (by simp [signedSlope, hall k (by omega)])
    have hbefore := ih (by omega) (fun j hj ↦ hall j (by omega))
    rw [Nat.add_succ, hgain, hbefore, Nat.cast_succ]
    ring

/-- The actual finite sampling law; `false` is the adverse sign. -/
noncomputable def coin : Measure Bool :=
  ENNReal.ofReal (3/4 : ℝ) • Measure.dirac true +
  ENNReal.ofReal (1/4 : ℝ) • Measure.dirac false

instance : IsProbabilityMeasure coin where
  measure_univ := by
    simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

theorem coin_adverse : coin {false} = ENNReal.ofReal (1/4 : ℝ) := by
  simp [coin, Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- The stochastic experiment really exists on the finite product sample space. -/
theorem canonical_iid (n : ℕ) :
    let P := Measure.pi (fun _ : Fin n ↦ coin)
    iIndepFun (fun i (ω : Fin n → Bool) ↦ ω i) P ∧
      ∀ i : Fin n, P.map (fun ω ↦ ω i) = coin := by
  exact ⟨iIndepFun_pi (X := fun _ : Fin n ↦ id) (fun _ ↦ aemeasurable_id),
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ coin) i).map_eq⟩

theorem coin_learning_problem {G : ℝ} (hG : 0 ≤ G) :
    PopulationLossOn ray coin (signedLoss G) G := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsl : Measurable (signedSlope G) := measurable_of_finite _
    exact (hsl.comp measurable_snd).mul (measurable_subtype_coe.comp measurable_fst)
  · intro z
    refine ⟨convex_Ici _, ?_⟩
    intro x _ y _ s t _ _ _
    simp only [signedLoss,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro x _ y _ z
    simp only [signedLoss, ← mul_sub, abs_mul, Real.norm_eq_abs]
    cases z <;> simp [signedSlope, abs_of_nonneg hG]
  · exact ⟨0, le_rfl, by simp⟩

theorem coin_risk (G v : ℝ) : populationRisk coin (signedLoss G) v = G*v/2 := by
  rw [populationRisk, coin, integral_add_measure]
  · simp [integral_smul_measure, signedLoss, signedSlope, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/4)]
    ring
  all_goals apply Integrable.smul_measure <;> simp

theorem coin_minimum {G : ℝ} (hG : 0 ≤ G) : IsMinOn (populationRisk coin (signedLoss G)) ray 0 := by
  apply isMinOn_iff.mpr
  intro x hx
  have hx' : 0 ≤ x := hx
  rw [coin_risk, coin_risk]
  nlinarith only [mul_nonneg hG hx']

theorem coin_excess {G : ℝ} (hG : 0 ≤ G) (v : ℝ) :
    excessRisk ray coin (signedLoss G) v = G*v/2 := by
  rw [excessRisk, optimalRisk_eq_of_min (by exact le_rfl : (0 : ℝ) ∈ ray) (coin_minimum hG), coin_risk, coin_risk]
  ring

private def tailIndices (n k : ℕ) (hk : k ≤ n) : Finset (Fin n) :=
  Finset.univ.map ⟨fun j : Fin k ↦ ⟨n-k+j.val, by omega⟩,
    fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

section Stochastic
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {z : ℕ → Ω → Bool} {W : ℕ → Ω → ℝ} {η G : ℝ}

/-- A suffix cylinder in the ORIGINAL probability space (which may also carry a random seed). -/
def tailEvent (z : ℕ → Ω → Bool) (n k : ℕ) (hk : k ≤ n) : Set Ω :=
  ⋂ i ∈ tailIndices n k hk, z i.val ⁻¹' {false}

theorem measurable_tail (hz : ∀ i < n, Measurable (z i)) (k : ℕ) (hk : k ≤ n) :
    MeasurableSet (tailEvent z n k hk) :=
  (tailIndices n k hk).measurableSet_biInter (fun i _ ↦ hz i.val i.isLt (measurableSet_singleton _))

omit [MeasurableSpace Ω] in
theorem tail_member {k : ℕ} {hk : k ≤ n} {ω : Ω} (he : ω ∈ tailEvent z n k hk) :
    ∀ j < k, z (n-k+j) ω = false := by
  intro j hj
  let i : Fin n := ⟨n-k+j, by omega⟩
  have hi : i ∈ tailIndices n k hk := Finset.mem_map.mpr ⟨⟨j,hj⟩, Finset.mem_univ _, rfl⟩
  exact mem_iInter₂.mp he i hi

omit [IsProbabilityMeasure P] in
theorem tail_probability (hz : ∀ i < n, Measurable (z i))
    (hi : iIndepFun (fun j : Fin n ↦ z j.val) P)
    (hlaw : ∀ i < n, P.map (z i) = coin) (k : ℕ) (hk : k ≤ n) :
    P.real (tailEvent z n k hk) = (1/4 : ℝ)^k := by
  have hsingle (j : Fin n) : P (z j.val ⁻¹' {false}) = ENNReal.ofReal (1/4 : ℝ) := by
    rw [← Measure.map_apply (hz _ j.isLt) (measurableSet_singleton _), hlaw _ j.isLt, coin_adverse]
  rw [measureReal_def, tailEvent, hi.measure_inter_preimage_eq_mul _ (fun _ _ ↦ measurableSet_singleton false)]
  simp [hsingle, tailIndices]

omit [IsProbabilityMeasure P] in
theorem terminal_on_event
    (hη : 0 ≤ η) (hG : 0 ≤ G)
    (hw : ∀ᵐ ω ∂P, ∀ i ≤ n, W i ω ∈ ray)
    (hs : ∀ᵐ ω ∂P, HasSteps ray (fun i ↦ W i ω) (fun i u ↦ signedLoss G u (z i ω)) η G n)
    {k : ℕ} (hk : k ≤ n) :
    ∀ᵐ ω ∂P, ω ∈ tailEvent z n k hk →
      k*η*G^2/2 ≤ excessRisk ray coin (signedLoss G) (W n ω) := by
  filter_upwards [hw,hs] with ω hf hstep
  intro he
  have hw₀ : 0 ≤ W (n-k) ω := hf _ (by omega)
  have hgain := forced_suffix hstep hη hG hf (show n-k+k ≤ n by omega) (tail_member he)
  rw [Nat.sub_add_cancel hk] at hgain
  rw [coin_excess hG, hgain]
  nlinarith only [mul_nonneg hG hw₀]

end Stochastic

noncomputable def lag (n : ℕ) (δ : ℝ) : ℕ :=
  min n ⌊Real.log (1/(2*δ))/Real.log 4⌋₊

/-- Quantitative floor choice including very small confidence: no asymptotic
or unstated rounding constant. -/
theorem lag_bounds (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/8) :
    lag n δ ≤ n ∧ 2*δ ≤ (1/4 : ℝ)^(lag n δ) ∧
      min (n : ℝ) (Real.log (Real.exp 1 / δ)) ≤ 10 * (lag n δ : ℕ) := by
  let q := Real.log (1/(2*δ))/Real.log 4
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hbase : (4 : ℝ) ≤ 1/(2*δ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hq : (1:ℝ) ≤ q := (le_div_iff₀ h4).mpr (by
    simpa using Real.log_le_log (by norm_num) hbase)
  have hfloor := Nat.floor_le (show 0 ≤ q by linarith)
  have hfloor1 : (1:ℝ) ≤ ⌊q⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff q).2 hq
  have hnq : (lag n δ : ℝ) ≤ q := le_trans (by exact_mod_cast (min_le_right n ⌊q⌋₊)) hfloor
  have hpow : (4:ℝ)^(lag n δ) ≤ 1/(2*δ) := (Real.log_le_log_iff (by positivity) (by positivity)).mp (by
    rw [Real.log_pow]
    exact (le_div_iff₀ h4).mp hnq)
  refine ⟨min_le_left _ _, ?_, ?_⟩
  · rw [one_div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [(le_div_iff₀ (by positivity)).mp hpow]
  · have hlog : Real.log (Real.exp 1 / δ) = 1 + Real.log 2 + q * Real.log 4 := by
      dsimp [q]
      rw [div_mul_cancel₀ _ h4.ne', Real.log_div (Real.exp_pos _).ne' hδ.ne', Real.log_exp,
        Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul (by norm_num) hδ.ne']
      ring
    have hqfloor := Nat.lt_floor_add_one q
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
    have htop := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < (4:ℝ) by norm_num))
      (show 0 ≤ q by linarith)
    have hlg : Real.log (Real.exp 1 / δ) ≤ 10 * (⌊q⌋₊ : ℝ) := by
      linarith only [hlog,h2,htop,hqfloor,hfloor1]
    change min (n:ℝ) _ ≤ 10 * ((min n ⌊q⌋₊ : ℕ) : ℝ)
    rcases le_total n ⌊q⌋₊ with h | h
    · rw [min_eq_left h]
      linarith only [min_le_left (n:ℝ) (Real.log (Real.exp 1 / δ)), Nat.cast_nonneg n (α := ℝ)]
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hlg

noncomputable def slowLaw : Measure Unit := Measure.dirac ()
def slowLoss (a v : ℝ) (_ : Unit) : ℝ := a*v

instance : IsProbabilityMeasure slowLaw := by unfold slowLaw; infer_instance

theorem slow_learning_problem {n : ℕ} {D G η : ℝ} (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hη : 0 ≤ η) :
    PopulationLossOn ray slowLaw (slowLoss (slowSlope n D G η)) G := by
  let a := slowSlope n D G η
  have ha : 0 ≤ a := le_min hG (by positivity)
  have hG' : a ≤ G := min_le_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact measurable_const.mul (measurable_subtype_coe.comp measurable_fst)
  · intro z
    refine ⟨convex_Ici _, ?_⟩
    intro x _ y _ s t _ _ _
    simp only [slowLoss,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro x _ y _ z
    change |a*x-a*y| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg ha,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hG' (abs_nonneg _)
  · exact ⟨0,le_rfl, by simp⟩

theorem slow_risk (a v : ℝ) : populationRisk slowLaw (slowLoss a) v = a*v := by
  simp [populationRisk, slowLaw, slowLoss]

theorem slow_minimum {a : ℝ} (ha : 0 ≤ a) : IsMinOn (populationRisk slowLaw (slowLoss a)) ray 0 := by
  apply isMinOn_iff.mpr
  intro x hx
  simpa only [slow_risk,mul_zero] using mul_nonneg ha (show 0 ≤ x from hx)

theorem slow_excess {a : ℝ} (ha : 0 ≤ a) (v : ℝ) :
    excessRisk ray slowLaw (slowLoss a) v = a*v := by
  simp only [excessRisk, optimalRisk_eq_of_min (by exact le_rfl : (0:ℝ) ∈ ray) (slow_minimum ha),
    slow_risk, mul_zero, sub_zero]

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence. -/
noncomputable def upperQuantile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (δ : ℝ) := sInf {r : ℝ | 0 ≤ r ∧ 1-δ ≤ P.real {ω | f ω ≤ r}}

/-- The only behavioral data in a run are feasibility, its start, observable
terminal output, and the actual simultaneous one-step hypothesis. In particular
there is no SGD/minimizer formula. Allowing arbitrary randomization and dependence
of the output also covers adapted learners using an independent internal seed. -/
structure Run {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L : ℕ → Ω → ℝ → ℝ) (x₀ η G : ℝ) (n : ℕ) where
  W : ℕ → Ω → ℝ
  terminal_measurable : Measurable (W n)
  initial : ∀ᵐ ω ∂P, W 0 ω = x₀
  feasible : ∀ᵐ ω ∂P, ∀ i ≤ n, W i ω ∈ ray
  steps : ∀ᵐ ω ∂P, HasSteps ray (fun i ↦ W i ω) (fun i ↦ L i ω) η G n

section Risk
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ → Ω → ℝ → ℝ} {x₀ η G : ℝ} {n : ℕ}

omit [IsProbabilityMeasure P] in
theorem Run.terminal_bounds (run : Run P L x₀ η G n) (hη : 0 ≤ η) (hG : 0 ≤ G) :
    ∀ᵐ ω ∂P, 0 ≤ run.W n ω ∧ run.W n ω ≤ x₀+n*(η*G) := by
  filter_upwards [run.steps,run.feasible,run.initial] with ω hs hw hstart
  have hm := hs.from_start hη hG (fun i hi ↦ hw i hi.le) le_rfl
  simp only [Real.norm_eq_abs] at hm
  exact ⟨hw n le_rfl, by linarith only [(abs_le.mp hm).2,hstart]⟩

theorem Run.integrable_output (run : Run P L x₀ η G n) (hη : 0 ≤ η) (hG : 0 ≤ G) :
    Integrable (run.W n) P := by
  apply (integrable_const (x₀+n*(η*G))).mono' run.terminal_measurable.aestronglyMeasurable
  filter_upwards [run.terminal_bounds hη hG] with ω hb
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

private theorem quantile_lower {f : Ω → ℝ} (hf : Measurable f)
    {B q δ : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ ω ∂P, f ω ≤ B) (hδ : 0 ≤ δ)
    (A : Set Ω) (hm : δ < P.real A) (ha : ∀ᵐ ω ∂P, ω ∈ A → q ≤ f ω) :
    q ≤ upperQuantile P f δ := by
  apply le_csInf
  · refine ⟨B, hB, ?_⟩
    have he : {ω | f ω ≤ B} =ᵐ[P] univ := by
      filter_upwards [hb] with ω hω
      simp [hω]
    rw [measureReal_congr he,probReal_univ]
    linarith
  · intro r hr
    by_contra! hbad
    have he : A ≤ᵐ[P] {ω | f ω ≤ r}ᶜ := by
      filter_upwards [ha] with ω hω
      exact fun hωA (hfr : f ω ≤ r) ↦ (not_le.mpr hbad) ((hω hωA).trans hfr)
    have hh : P.real A ≤ P.real {ω | f ω ≤ r}ᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)
    rw [probReal_compl_eq_one_sub (measurableSet_le hf measurable_const)] at hh
    linarith only [hm, hh, hr.2]

end Risk

section Final
variable {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
  {n : ℕ} {D G η δ : ℝ} {z : ℕ → Ω₁ → Bool}

/-- The two concrete instances already give the required worst-case lower bounds:
the maximum of their actual expected risks/upper quantiles is bounded below.
The pair may consist of *any* admissible runs on these instances, in particular
the outputs of one fixed learner on both, without knowledge of which law holds. -/
theorem sharp_small (hn : 0 < n) (hD : 0 < D) (hG : 0 < G) (hη : 0 < η)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (slow : Run P₀ (fun _ _ v ↦ slowSlope n D G η*v) D η G n)
    (coinRun : Run P₁ (fun t ω v ↦ signedLoss G v (z t ω)) 0 η G n)
    (hz : ∀ i < n, Measurable (z i)) (hi : iIndepFun (fun j : Fin n ↦ z j.val) P₁)
    (hlaw : ∀ i < n, P₁.map (z i) = coin) :
    let Y₀ := fun ω ↦ excessRisk ray slowLaw (slowLoss (slowSlope n D G η)) (slow.W n ω)
    let Y₁ := fun ω ↦ excessRisk ray coin (signedLoss G) (coinRun.W n ω)
    (min (D*G) (D^2/(n*η)) + η*G^2)/16 ≤ max (∫ ω, Y₀ ω ∂P₀) (∫ ω, Y₁ ω ∂P₁) ∧
    (min (D*G) (D^2/(n*η)) + η*G^2*min (n:ℝ) (Real.log (Real.exp 1 / δ)))/40 ≤
      max (upperQuantile P₀ Y₀ δ) (upperQuantile P₁ Y₁ δ) := by
  let a := slowSlope n D G η
  have ha : 0 ≤ a := le_min hG.le (by positivity)
  let f : Ω₀ → ℝ := fun ω ↦ a * slow.W n ω
  let g : Ω₁ → ℝ := fun ω ↦ G * coinRun.W n ω / 2
  simp only [slow_excess (show 0 ≤ slowSlope n D G η from ha), coin_excess hG.le]
  let b := min (D*G) (D^2/(n*η))
  have hf : Measurable f := measurable_const.mul slow.terminal_measurable
  have hg : Measurable g := (measurable_const.mul coinRun.terminal_measurable).div_const _
  have hfi : Integrable f P₀ := (slow.integrable_output hη.le hG.le).const_mul _
  have hgi : Integrable g P₁ := ((coinRun.integrable_output hη.le hG.le).const_mul _).div_const _
  have hslow : ∀ᵐ ω ∂P₀, b/4 ≤ f ω := by
    filter_upwards [slow.steps,slow.feasible,slow.initial] with ω hs hw hstart
    exact slow_witness hn hD.le hη hG.le hw hstart hs
  have hmean₀ : b/4 ≤ ∫ ω, f ω ∂P₀ := by
    simpa using integral_mono_ae (integrable_const (b/4)) hfi hslow
  have hq₀ : b/4 ≤ upperQuantile P₀ f δ := by
    apply quantile_lower hf (B := a*(D+n*(η*G))) (by positivity) ?_ hδ.le univ ?_ ?_
    · filter_upwards [slow.terminal_bounds hη.le hG.le] with ω hω
      exact mul_le_mul_of_nonneg_left hω.2 ha
    · simp only [probReal_univ]; linarith
    · filter_upwards [hslow] with ω hω
      exact fun _ ↦ hω
  have hone : 1 ≤ n := hn
  let A := tailEvent z n 1 hone
  have hA := measurable_tail hz 1 hone
  have hpA : P₁.real A = 1/4 := by simpa [A] using tail_probability hz hi hlaw 1 hone
  have hind : ∀ᵐ ω ∂P₁, A.indicator (fun _ ↦ η*G^2/2) ω ≤ g ω := by
    filter_upwards [terminal_on_event hη.le hG.le coinRun.feasible coinRun.steps hone,coinRun.feasible]
      with ω hω hw
    by_cases he : ω ∈ A
    · rw [indicator_of_mem he]
      simpa only [Nat.cast_one,one_mul,coin_excess hG.le] using hω he
    · rw [indicator_of_notMem he]
      exact div_nonneg (mul_nonneg hG.le (hw n le_rfl)) (by norm_num)
  have hmean₁ := integral_mono_ae ((integrable_const _).indicator hA) hgi hind
  rw [integral_indicator_const _ hA, show P₁.real (tailEvent z n 1 hone) = 1/4 from hpA, smul_eq_mul] at hmean₁
  obtain ⟨hk,hprob,hlength⟩ := lag_bounds n hδ hδ'
  let k := lag n δ
  have hq₁ : (k:ℝ)*η*G^2/2 ≤ upperQuantile P₁ g δ := by
    apply quantile_lower hg (B := G*(n*(η*G))/2) (by positivity) ?_ hδ.le (tailEvent z n k hk) ?_ ?_
    · filter_upwards [coinRun.terminal_bounds hη.le hG.le] with ω hw
      dsimp [g]
      gcongr
      simpa using hw.2
    · rw [tail_probability hz hi hlaw]
      exact lt_of_lt_of_le (by linarith : δ < 2*δ) hprob
    · simpa only [coin_excess hG.le,g] using
        (terminal_on_event hη.le hG.le coinRun.feasible coinRun.steps hk)
  have hb0 : 0 ≤ b := le_min (by positivity) (by positivity)
  have hcharge := mul_le_mul_of_nonneg_left hlength (show 0 ≤ η*G^2 by positivity)
  change (b+η*G^2)/16 ≤ max (∫ ω, f ω ∂P₀) (∫ ω, g ω ∂P₁) ∧
    (b+η*G^2*min (n:ℝ) (Real.log (Real.exp 1 / δ)))/40 ≤ max (upperQuantile P₀ f δ) (upperQuantile P₁ g δ)
  constructor
  · linarith only [hmean₀.trans (le_max_left _ (∫ ω, g ω ∂P₁)),
                   hmean₁.trans (le_max_right (∫ ω, f ω ∂P₀) _), hb0]
  · nlinarith only [hq₀.trans (le_max_left _ (upperQuantile P₁ g δ)),
                    hq₁.trans (le_max_right (upperQuantile P₀ f δ) _),hcharge,hb0]
end Final

section Embedding
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

def lineRay (e : E) : Set E := (fun x : ℝ ↦ x • e) '' ray

theorem line_isometry {e : E} (he : ‖e‖ = 1) : Isometry (fun x : ℝ ↦ x • e) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one]

theorem line_domain {e : E} (he : ‖e‖ = 1) :
    (lineRay e).Nonempty ∧ IsClosed (lineRay e) ∧ Convex ℝ (lineRay e) := by
  refine ⟨⟨(0:ℝ) • e, 0, le_rfl, rfl⟩, (line_isometry he).isClosedEmbedding.isClosedMap _ isClosed_Ici, ?_⟩
  exact (convex_Ici (𝕜 := ℝ) (0:ℝ)).linear_image (LinearMap.toSpanSingleton ℝ E e)

theorem coord_line {e : E} (he : ‖e‖ = 1) (x : ℝ) : ⟪e, x • e⟫ = x := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq,he]; ring

theorem line_pullback {e : E} (he : ‖e‖ = 1) {W : ℕ → E} {L : ℕ → ℝ → ℝ}
    {η G : ℝ} {n : ℕ} (hw : ∀ i ≤ n, W i ∈ lineRay e)
    (hs : HasSteps (lineRay e) W (fun i v ↦ L i ⟪e,v⟫) η G n) :
    HasSteps ray (fun i ↦ ⟪e,W i⟫) L η G n := by
  intro i hi u hu
  obtain ⟨a,_,ha⟩ := hw i hi.le
  obtain ⟨b,_,hb⟩ := hw (i+1) hi
  have h := hs i hi (u • e) ⟨u,hu,rfl⟩
  simpa only [← ha, ← hb, coord_line he, ← sub_smul, norm_smul, he, mul_one] using h

theorem line_excess {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (loss : ℝ → Z → ℝ)
    {e : E} (he : ‖e‖ = 1) (x : ℝ) :
    excessRisk (lineRay e) μ (fun w ↦ loss ⟪e,w⟫) (x • e) = excessRisk ray μ loss x := by
  have hp (y : ℝ) : populationRisk μ (fun w ↦ loss ⟪e,w⟫) (y • e) = populationRisk μ loss y := by
    simp only [populationRisk,coord_line he]
  have him : populationRisk μ (fun w ↦ loss ⟪e,w⟫) '' lineRay e = populationRisk μ loss '' ray := by
    ext r
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,(hp y).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y • e,⟨y,hy,rfl⟩,hp y⟩
  simp only [excessRisk,optimalRisk,hp,him]

private theorem coord_mem {e : E} (he : ‖e‖ = 1) {w : E} (hw : w ∈ lineRay e) :
    ⟪e,w⟫ ∈ ray := by
  obtain ⟨x,hx,rfl⟩ := hw
  simpa only [coord_line he] using hx

theorem line_learning_problem [MeasurableSpace E] [BorelSpace E]
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {loss : ℝ → Z → ℝ} {G : ℝ}
    {e : E} (he : ‖e‖ = 1) (p : PopulationLossOn ray μ loss G) :
    PopulationLossOn (lineRay e) μ (fun w ↦ loss ⟪e,w⟫) G := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let c : lineRay e → ray := fun w ↦ ⟨⟪e,(w:E)⟫,coord_mem he w.2⟩
    have hcoord : Continuous (fun w : lineRay e ↦ ⟪e,(w:E)⟫) :=
      continuous_const.inner continuous_subtype_val
    have hc : Measurable c := hcoord.measurable.subtype_mk
    exact p.joint_measurable.comp ((hc.comp measurable_fst).prodMk measurable_snd)
  · intro z
    refine ⟨(line_domain he).2.2, ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    simpa only [inner_add_right, real_inner_smul_right, coord_line he, smul_eq_mul]
      using (p.sample_convex z).2 hx hy ha hb hab
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z
    simpa only [coord_line he, ← sub_smul, norm_smul, he, mul_one] using p.sample_lipschitz x hx y hy z
  · obtain ⟨x,hx,hi⟩ := p.anchor
    exact ⟨x • e,⟨x,hx,rfl⟩,by simpa only [coord_line he] using hi⟩

theorem line_minimum {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (loss : ℝ → Z → ℝ) {e : E} (he : ‖e‖ = 1)
    (hmin : IsMinOn (populationRisk μ loss) ray 0) {D : ℝ} (hD : 0 ≤ D) :
    IsMinOn (populationRisk μ (fun w ↦ loss ⟪e,w⟫)) (lineRay e) 0 ∧
      (0:E) ∈ lineRay e ∧ ‖D • e - (0:E)‖ = D := by
  refine ⟨?_, ⟨0, le_rfl, zero_smul _ _⟩, by simp [norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hD]⟩
  apply isMinOn_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  simpa only [populationRisk, inner_zero_right, coord_line he] using isMinOn_iff.mp hmin x hx

/-- Arbitrary ambient-space states on the embedded ray; no particular
selection rule, deterministic function of the signs, or independence of the
states is required. Projection to one coordinate is proved valid below. -/
structure EmbeddedRun [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : E) (L : ℕ → Ω → ℝ → ℝ) (x₀ η G : ℝ) (n : ℕ) where
  W : ℕ → Ω → E
  terminal_measurable : Measurable (W n)
  initial : ∀ᵐ ω ∂P, W 0 ω = x₀ • e
  feasible : ∀ᵐ ω ∂P, ∀ i ≤ n, W i ω ∈ lineRay e
  steps : ∀ᵐ ω ∂P, HasSteps (lineRay e) (fun i ↦ W i ω) (fun i v ↦ L i ω ⟪e,v⟫) η G n

noncomputable def EmbeddedRun.pull [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : E} {L : ℕ → Ω → ℝ → ℝ}
    {x₀ η G : ℝ} {n : ℕ} (r : EmbeddedRun P e L x₀ η G n) (he : ‖e‖ = 1) :
    Run P L x₀ η G n where
  W i ω := ⟪e,r.W i ω⟫
  terminal_measurable := (continuous_const.inner continuous_id).measurable.comp r.terminal_measurable
  initial := by filter_upwards [r.initial] with ω h; rw [h,coord_line he]
  feasible := by filter_upwards [r.feasible] with ω h; exact fun i hi ↦ coord_mem he (h i hi)
  steps := by filter_upwards [r.feasible,r.steps] with ω hf hs; exact line_pullback he hf hs

private theorem quantile_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (h : f =ᵐ[P] g) (δ : ℝ) : upperQuantile P f δ = upperQuantile P g δ := by
  have hp (r : ℝ) : P.real {ω | f ω ≤ r} = P.real {ω | g ω ≤ r} := by
    apply measureReal_congr
    filter_upwards [h] with ω hh
    simp only [hh]
  unfold upperQuantile
  simp_rw [hp]

private theorem EmbeddedRun.excess_ae [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : E} {L : ℕ → Ω → ℝ → ℝ}
    {x₀ η G : ℝ} {n : ℕ} (r : EmbeddedRun P e L x₀ η G n) (he : ‖e‖ = 1)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (loss : ℝ → Z → ℝ) :
    (fun ω ↦ excessRisk (lineRay e) μ (fun w ↦ loss ⟪e,w⟫) (r.W n ω)) =ᵐ[P]
      fun ω ↦ excessRisk ray μ loss ((r.pull he).W n ω) := by
  filter_upwards [r.feasible] with ω hf
  obtain ⟨x,_,hx⟩ := hf n le_rfl
  change excessRisk _ _ _ _ = excessRisk _ _ _ ⟪e, r.W n ω⟫
  rw [← hx, coord_line he, line_excess _ _ he]

theorem sharp_small_embedded [MeasurableSpace E] [BorelSpace E]
    {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {n : ℕ} {D G η δ : ℝ} {z : ℕ → Ω₁ → Bool} {e : E} (he : ‖e‖ = 1)
    (hn : 0 < n) (hD : 0 < D) (hG : 0 < G) (hη : 0 < η) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (slow : EmbeddedRun P₀ e (fun _ _ v ↦ slowSlope n D G η*v) D η G n)
    (coinRun : EmbeddedRun P₁ e (fun t ω v ↦ signedLoss G v (z t ω)) 0 η G n)
    (hz : ∀ i < n, Measurable (z i)) (hi : iIndepFun (fun j : Fin n ↦ z j.val) P₁)
    (hlaw : ∀ i < n, P₁.map (z i) = coin) :
    let Y₀ := fun ω ↦ excessRisk (lineRay e) slowLaw (fun w ↦ slowLoss (slowSlope n D G η) ⟪e,w⟫) (slow.W n ω)
    let Y₁ := fun ω ↦ excessRisk (lineRay e) coin (fun w ↦ signedLoss G ⟪e,w⟫) (coinRun.W n ω)
    (min (D*G) (D^2/(n*η)) + η*G^2)/16 ≤ max (∫ ω, Y₀ ω ∂P₀) (∫ ω, Y₁ ω ∂P₁) ∧
    (min (D*G) (D^2/(n*η)) + η*G^2*min (n:ℝ) (Real.log (Real.exp 1/δ)))/40 ≤
      max (upperQuantile P₀ Y₀ δ) (upperQuantile P₁ Y₁ δ) := by
  dsimp only
  have h₀ := slow.excess_ae he slowLaw (slowLoss (slowSlope n D G η))
  have h₁ := coinRun.excess_ae he coin (signedLoss G)
  rw [integral_congr_ae h₀, integral_congr_ae h₁, quantile_congr h₀, quantile_congr h₁]
  exact sharp_small hn hD hG hη hδ hδ' (slow.pull he) (coinRun.pull he) hz hi hlaw

theorem euclidean_direction {d : ℕ} (hd : 0 < d) :
    ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 := by
  refine ⟨EuclideanSpace.single ⟨0,hd⟩ (1:ℝ), ?_⟩
  simp [EuclideanSpace.single]

end Embedding

/-- To pass from the explicit pair to any larger bounded-above set of
performance values, one only needs membership of its two witness values.
No library upper rate is used by the witness bounds. -/
theorem worst_case_of_witnesses {S : Set ℝ} {q a b : ℝ} (hS : BddAbove S)
    (ha : a ∈ S) (hb : b ∈ S) (hq : q ≤ max a b) : q ≤ sSup S :=
  hq.trans (max_le (le_csSup hS ha) (le_csSup hS hb))

end LastIterate.SmallStep
