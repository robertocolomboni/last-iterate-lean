module

public import LastIterate.Scalar.ProductRun
public import LastIterate.Scalar.ProductMoments
public import LastIterate.Localization.Confidence
import Mathlib.Tactic.Linarith

/-! # Coordinate confidence and moments from the d=1 initial-distance theorem -/
public section
namespace LastIterate.Scalar.Product
open Set Filter MeasureTheory Real Metric
open scoped NNReal
universe u v
variable {Z : Type u} {Ω : Type v} [MeasurableSpace Z] [MeasurableSpace Ω]
variable {H : Set ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
variable {f : ℝ → Z → ℝ} {η G C : ℝ} {n : ℕ} {w : H} {seed : InitialInformation Ω}
variable {W : ℕ → Ω → H} {z : ℕ → Ω → Z}

/-- The distance R may vanish: the proved main confidence statement
allows the actual zero initial distance without approximation. -/
theorem scalar_tail (main : InitialConfidence.{u,v} C) (hC : 0<C) (r : FiniteSampleRun P μ H f η G n w seed W z)
    (l : PopulationLossOn H μ f G) (hη : 0<η) (hG : 0<G) (hH : Convex ℝ H) (hclosed : IsClosed H)
    (hn : 0<n) (u : H) (hu : IsMinOn (populationRisk μ f) H u) {t : ℝ} (ht : 0<t) :
    P.real {ω | 2*C*(|w.val-u.val|^2/(n*η)+η*G^2)+(2*C*η*G^2)*t < excessRisk H μ f (W n ω)} ≤ exp (-t) := by
  let e := Coordinates.scalar
  let F (x) := f (e.symm x)
  let H' := Coordinates.domain e H
  let u' := Coordinates.point e u
  let w' := Coordinates.point e w
  have hu' : IsMinOn (populationRisk μ F) H' (u':) := by
    apply isMinOn_iff.mpr
    intro y hy
    simpa [F,u',Coordinates.point,populationRisk] using isMinOn_iff.mp hu (e.symm y) hy
  have hd : infDist (w':Signs.RowVector 1) (riskMinimizers H' μ F) ≤ |w.val-u.val| := by
    have hm : (u':Signs.RowVector 1)∈riskMinimizers H' μ F :=
      ⟨u'.2,(optimalRisk_eq_of_min u'.2 hu').symm⟩
    apply (infDist_le_dist_of_mem hm).trans_eq
    change dist (e w) (e u)=_
    rw [e.dist_map,Real.dist_eq]
  have hδ : exp (-t)<1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h := (main (Coordinates.run e r) (Coordinates.population e l) hη hG (Coordinates.convex e hH)
    (Coordinates.closed e hclosed) ⟨_,u'.2,hu'⟩ hd (by decide) hn (exp (-t)) (exp_pos _) hδ).1
  apply (measureReal_mono ?_).trans h
  intro ω hω
  simp only [Function.comp_apply,Coordinates.risk,Nat.cast_one,one_pow,sqrt_one,mul_one,one_mul]
  rw [log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
  change _ < excessRisk H μ f (W n ω)
  change 2*C*(|w.val-u.val|^2/(n*η)+η*G^2)+(2*C*η*G^2)*t < _ at hω
  let A := |w.val-u.val|^2/(n*η)
  have hA : 0≤A := by dsimp [A]; positivity
  apply lt_of_le_of_lt _ hω
  change C*(A+η*G^2*(1+(1- -t)))≤2*C*(A+η*G^2)+(2*C*η*G^2)*t
  nlinarith only [mul_nonneg hC.le hA,
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hη.le) (sq_nonneg G)) ht.le]

theorem scalar_lp (main : InitialConfidence.{u,v} C) (hC : 0<C) (r : FiniteSampleRun P μ H f η G n w seed W z)
    (l : PopulationLossOn H μ f G) (hη : 0<η) (hG : 0≤G) (hH : Convex ℝ H) (hclosed : IsClosed H)
    (hn : 0<n) (u : H) (hu : IsMinOn (populationRisk μ f) H u) (p : ℝ≥0) (hp : 1≤p) :
    let X ω := excessRisk H μ f (W n ω)
    MemLp X p P ∧ lpNorm X p P ≤ 4100*C*(|w.val-u.val|^2/(n*η)+(p:ℝ)*η*G^2) := by
  intro X
  have hX (ω) : 0≤X ω := excessRisk_nonneg (W n ω).2 ⟨_,u.2,hu⟩
  have hmX : Measurable X :=
    ((l.joint_measurable.stronglyMeasurable.integral_prod_right'.measurable).comp
      ((r.adapted n le_rfl).mono (r.filtration.le n) le_rfl)).sub_const _
  rcases eq_or_lt_of_le hG with h | hG
  · subst G
    have hzero : X=0 := by
      funext ω
      have hx := l.abs_risk_sub_le (W n ω).2 u.2
      simp only [zero_mul,abs_nonpos_iff] at hx
      change populationRisk μ f (W n ω)-optimalRisk H μ f=0
      rwa [optimalRisk_eq_of_min u.2 hu]
    rw [hzero]
    exact ⟨MemLp.zero,(by simp; positivity)⟩
  have hcap : ∀ᵐ ω ∂P,X ω ≤ |w.val-u.val| * G + n*η*G^2 := by
    filter_upwards [r.steps,r.initial] with ω hs hinit
    apply hs.population_excess_cap l hη.le hG.le (fun i _ ↦ (W i ω).2) hclosed ⟨_,u.2,hu⟩ _ le_rfl
    rw [hinit]
    exact (infDist_le_dist_of_mem (show (u:ℝ)∈riskMinimizers H μ f from ⟨u.2,(optimalRisk_eq_of_min u.2 hu).symm⟩)).trans_eq (Real.dist_eq ..)
  obtain ⟨hLp,hupp⟩ := lp_affine_tail hmX hX hcap (by positivity) (by positivity)
    (fun _ ht ↦ scalar_tail main hC r l hη hG hH hclosed hn u hu ht) p hp
  refine ⟨hLp,hupp.trans ?_⟩
  have hp' : (1:ℝ)≤p := by exact_mod_cast hp
  let A := |w.val-u.val|^2/(n*η)
  have hA : 0≤A := by dsimp [A]; positivity
  change 2*C*(A+η*G^2)+2*C*η*G^2*(2048*(p:ℝ))≤4100*C*(A+(p:ℝ)*η*G^2)
  nlinarith only [mul_nonneg hC.le hA,
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hη.le) (sq_nonneg G)) (sub_nonneg.mpr hp'),
    mul_nonneg (mul_nonneg hC.le hη.le) (sq_nonneg G)]

end LastIterate.Scalar.Product
