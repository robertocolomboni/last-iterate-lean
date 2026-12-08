module

public import LastIterate.Scalar.ProductCoordinate
public import LastIterate.Scalar.ProductMarkov
import Mathlib.Tactic.Linarith

/-! # Uniform bounded-slope rates on arbitrary products of closed intervals -/
public section
namespace LastIterate.Scalar.Product
open Set Filter MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators NNReal
universe u v
variable {d n : ℕ} {Z : Type u} {Ω : Type v} [MeasurableSpace Z] [MeasurableSpace Ω]
variable {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
variable {I : Fin d → Set ℝ} {f : Fin d → ℝ → Z → ℝ} {L : Fin d → Z → ℝ} {g : Fin d → ℝ}

/-- Only the total raw loss, not each of its uncentered offsets, needs
to be jointly measurable and integrable at a single feasible anchor. -/
structure UniformData (μ : Measure Z) (I : Fin d → Set ℝ) (f : Fin d → ℝ → Z → ℝ)
    (L : Fin d → Z → ℝ) (g : Fin d → ℝ) (r : Box I) : Prop where
  closed : ∀ j,IsClosed (I j)
  intervals : ∀ j,Convex ℝ (I j)
  anchor : Integrable (total f (ambient r)) μ
  joint : Measurable (fun q : Box I × Z ↦ total f (ambient q.1) q.2)
  convex : ∀ j z,ConvexOn ℝ (I j) (fun v ↦ f j v z)
  lip : ∀ j z,LipschitzOnWith (L j z).toNNReal (fun v ↦ f j v z) (I j)
  nonneg : ∀ j z,0≤L j z
  bound : ∀ j z,L j z≤g j

namespace UniformData
variable {r : Box I} (a : UniformData μ I f L g r)
include a

omit [IsProbabilityMeasure μ] in
theorem component (j : Fin d) : PopulationLossOn (I j) μ (centered f r j) (g j) :=
  centered_population r a.joint a.convex a.lip a.nonneg a.bound j

theorem g_nonneg (j : Fin d) : 0≤g j :=
  let z := (nonempty_of_isProbabilityMeasure μ).some
  (a.nonneg j z).trans (a.bound j z)

/-- Pathwise bounded-box cap, for every feasible x even without
choosing a population minimizer. B and G are Euclidean box/slope bounds. -/
theorem box_cap {b : Fin d → ℝ} {B G : ℝ} (hb : ∀ j (x y : I j),|x.val-y.val|≤b j)
    (hB : 0≤B) (hG : 0≤G) (hsB : ∑ j,(b j)^2≤B^2) (hsG : ∑ j,(g j)^2≤G^2) (x : Box I) :
    excessRisk (domain I) μ (total f) (ambient x)≤B*G := by
  have hsplit (y : Box I) := risk_split f r y a.anchor (fun j ↦ (a.component j).integrable (y j).2)
  have hdist (y : Box I) : populationRisk μ (total f) (ambient x)-populationRisk μ (total f) (ambient y)≤B*G := by
    rw [hsplit x,hsplit y,add_sub_add_left_eq_sub,← sum_sub_distrib]
    calc
      _ ≤ ∑ j,b j*g j := sum_le_sum (fun j _ ↦ by
        have hh := (le_abs_self _).trans ((a.component j).abs_risk_sub_le (x j).2 (y j).2)
        rw [Real.norm_eq_abs] at hh
        exact hh.trans ((mul_le_mul_of_nonneg_left (hb j _ _) (a.g_nonneg j)).trans_eq (mul_comm ..)))
      _ ≤ sqrt (∑ j,(b j)^2) * sqrt (∑ j,(g j)^2) := Real.sum_mul_le_sqrt_mul_sqrt ..
      _ ≤ _ := mul_le_mul (sqrt_le_iff.mpr ⟨hB,hsB⟩) (sqrt_le_iff.mpr ⟨hG,hsG⟩) (sqrt_nonneg _) hB
  have hlow : populationRisk μ (total f) (ambient x)-B*G ≤ optimalRisk (domain I) μ (total f) := by
    unfold optimalRisk
    refine le_csInf (s := populationRisk μ (total f) '' domain I)
      ⟨_,ambient r,(show ambient r∈domain I from fun j ↦ (r j).2),rfl⟩ ?_
    rintro _ ⟨y,hy,rfl⟩
    exact sub_le_comm.mp (hdist (fun j ↦ ⟨y j,hy j⟩))
  exact sub_le_comm.mpr hlow

variable {w : Box I} {η D G : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → Box I} {z : ℕ → Ω → Z}

/-- Minkowski uses all coordinates on one probability space; neither
the coordinate processes nor the component losses are assumed independent. -/
theorem total_lp {C : ℝ} (main : InitialConfidence.{u,v} C) (hC : 0<C)
    (run : JointRun P μ I f η L n w seed W z) (pstar : Box I)
    (hmin : IsMinOn (populationRisk μ (total f)) (domain I) (ambient pstar))
    (hd : ∑ j,((w j:ℝ)-pstar j)^2≤D^2) (hg : ∑ j,(g j)^2≤G^2) (hη : 0<η) (hn : 0<n)
    (p : ℝ≥0) (hp : 1≤p) :
    let X ω := excessRisk (domain I) μ (total f) (ambient (W n ω))
    MemLp X p P ∧ lpNorm X p P ≤ 4100*C*(D^2/(n*η)+(p:ℝ)*(η*G^2)) := by
  intro X
  let Y j (ω : Ω) := excessRisk (I j) μ (centered f r j) (W n ω j)
  have hu j := coordinate_minimum r pstar a.anchor (fun j v ↦ (a.component j).integrable v.2) hmin j
  have hLp (j : Fin d) := scalar_lp main hC (run.coordinate r a.nonneg a.bound j) (a.component j)
    hη (a.g_nonneg j) (a.intervals j) (a.closed j) hn (pstar j) (hu j) p hp
  have he : X = ∑ j,Y j := by
    funext ω
    simpa [Y,X] using excess_split r pstar a.anchor (fun j v ↦ (a.component j).integrable v.2) hu (W n ω)
  rw [he]
  refine ⟨memLp_finsetSum' _ (fun j _ ↦ (hLp j).1),?_⟩
  apply (lpNorm_sum_le (fun j _ ↦ (hLp j).1) (by exact_mod_cast hp)).trans
  apply (sum_le_sum (fun j _ ↦ (hLp j).2)).trans
  simp only [sq_abs,← mul_sum,sum_add_distrib,← sum_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (div_le_div_of_nonneg_right hd (by positivity))
    ((mul_le_mul_of_nonneg_left hg (by positivity : 0≤(p:ℝ)*η)).trans_eq (mul_assoc ..))

theorem total_rates {C : ℝ} (main : InitialConfidence.{u,v} C) (hC : 0<C)
    (run : JointRun P μ I f η L n w seed W z) (pstar : Box I)
    (hmin : IsMinOn (populationRisk μ (total f)) (domain I) (ambient pstar))
    (hd : ∑ j,((w j:ℝ)-pstar j)^2≤D^2) (hg : ∑ j,(g j)^2≤G^2) (hη : 0<η) (hn : 0<n) :
    let X ω := excessRisk (domain I) μ (total f) (ambient (W n ω))
    let K := exp 1*(4100*C)
    (∫ ω,X ω ∂P) ≤ K*(D^2/(n*η)+η*G^2) ∧ ∀ δ : ℝ,0<δ → δ<1 →
      P.real {ω | K*(D^2/(n*η)+η*G^2*log (exp 1/δ))<X ω}≤δ ∧
      1-δ≤P.real {ω | X ω≤K*(D^2/(n*η)+η*G^2*log (exp 1/δ))} := by
  intro X K
  have hW := (run.adapted n le_rfl).mono
    (sampleHistory_le run.seed_le (fun j ↦ measurable_iff_comap_le.mp (run.observed j)) n) le_rfl
  have hm : Measurable X := (a.joint.stronglyMeasurable.integral_prod_right'.measurable.comp hW).sub_const _
  exact rates_of_moments hm (fun ω ↦ excessRisk_nonneg (fun j ↦ (W n ω j).2)
    ⟨_,fun j ↦ (pstar j).2,hmin⟩) (by positivity) (by positivity) (by positivity)
    (a.total_lp main hC run pstar hmin hd hg hη hn)

end UniformData
end LastIterate.Scalar.Product
