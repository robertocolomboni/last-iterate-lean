module

public import LastIterate.Scalar.ProductBox
public import LastIterate.Normalization.Isometric
import Mathlib.Tactic.Linarith

/-! # Separable experiments and their coordinate runs in the same filtration -/
public section
namespace LastIterate.Scalar.Product
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {d n : ℕ} {Z Ω : Type*} [mZ : MeasurableSpace Z] [mΩ : MeasurableSpace Ω]
variable {μ : Measure Z} {P : Measure Ω} {I : Fin d → Set ℝ} {f : Fin d → ℝ → Z → ℝ}
variable {η : ℝ} {L : Fin d → Z → ℝ} {G : Fin d → ℝ}

/-- One iid observation per time, shared by the entire vector. There is no
independence condition between component losses of the same observation. -/
structure JointRun (P : Measure Ω) (μ : Measure Z) (I : Fin d → Set ℝ) (f : Fin d → ℝ → Z → ℝ)
    (η : ℝ) (L : Fin d → Z → ℝ) (n : ℕ) (w : Box I) (seed : InitialInformation Ω)
    (W : ℕ → Ω → Box I) (z : ℕ → Ω → Z) : Prop where
  seed_le : seed.field ≤ mΩ
  observed : ∀ i : Fin n,Measurable (z i.val)
  independent : iIndepFun (fun i : Fin n ↦ z i.val) P
  law : ∀ i : Fin n,P.map (z i.val)=μ
  seed_independent : Indep seed.field (⨆ i : Fin n,mZ.comap (z i.val)) P
  initial : ∀ᵐ ω ∂P,W 0 ω=w
  adapted : ∀ t≤n, Measurable[sampleHistory seed.field (fun i : Fin n ↦ mZ.comap (z i.val)) t] (W t)
  steps : ∀ᵐ ω ∂P,∀ i<n,∀ (j : Fin d) (u : I j),
    2*η*(f j (W i ω j) (z i ω)-f j u (z i ω)) ≤
      ((W i ω j:ℝ)-u)^2-((W (i+1) ω j:ℝ)-u)^2+η^2*(L j (z i ω))^2

/-- Each actual coordinate run still uses the whole vector's history,
so adversarial choices in an adapted vector update are included. -/
theorem JointRun.coordinate {w : Box I} {seed : InitialInformation Ω} {W : ℕ → Ω → Box I}
    {z : ℕ → Ω → Z} (run : JointRun P μ I f η L n w seed W z) (r : Box I)
    (hL : ∀ j z,0≤L j z) (hG : ∀ j z,L j z≤G j) (j : Fin d) :
    FiniteSampleRun P μ (I j) (centered f r j) η (G j) n (w j) seed (fun t ω ↦ W t ω j) z := by
  refine ⟨run.seed_le,run.observed,run.independent,run.law,run.seed_independent,
    run.initial.mono (fun ω h ↦ congrFun h j),fun t h ↦ (measurable_pi_apply j).comp (run.adapted t h),?_⟩
  filter_upwards [run.steps] with ω h
  intro i hi u hu
  have hs := h i hi j ⟨u,hu⟩
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hL j (z i ω)) (hG j (z i ω)) 2) (sq_nonneg η)
  simp only [centered,Real.norm_eq_abs,sq_abs] at *
  linarith only [hs,hsq]

/-- Centered coordinate objectives have the uniform sample-Lipschitz
property needed by the one-dimensional main theorem, on unbounded intervals too. -/
theorem centered_population (r : Box I)
    (h : Measurable (fun q : Box I × Z ↦ total f (ambient q.1) q.2))
    (hc : ∀ j z,ConvexOn ℝ (I j) (fun v ↦ f j v z))
    (hl : ∀ j z,LipschitzOnWith (L j z).toNNReal (fun v ↦ f j v z) (I j))
    (hL : ∀ j z,0≤L j z) (hG : ∀ j z,L j z≤G j) (j : Fin d) :
    PopulationLossOn (I j) μ (centered f r j) (G j) := by
  refine ⟨centered_meas f r j h,?_,?_,r j,(r j).2,?_⟩
  · intro z
    refine ⟨(hc j z).1,?_⟩
    intro x hx y hy a b ha hb hab
    have hh := (hc j z).2 hx hy ha hb hab
    simp only [centered,smul_eq_mul] at *
    nlinarith only [hh,congrArg (fun t : ℝ ↦ t*f j (r j) z) hab]
  · intro x hx y hy z
    have hh := (hl j z).dist_le_mul _ hx _ hy
    simp only [centered,sub_sub_sub_cancel_right,Real.dist_eq,Real.norm_eq_abs,
      Real.coe_toNNReal _ (hL j z)] at *
    exact hh.trans (mul_le_mul_of_nonneg_right (hG j z) (abs_nonneg _))
  · rw [show centered f r j (r j)=fun _ ↦ (0:ℝ) by funext z; simp [centered]]
    exact integrable_zero ..

theorem coordinate_minimum [IsProbabilityMeasure μ] (r p : Box I)
    (h₀ : Integrable (total f (ambient r)) μ) (hi : ∀ j (v : I j),Integrable (centered f r j v) μ)
    (hp : IsMinOn (populationRisk μ (total f)) (domain I) (ambient p)) (j : Fin d) :
    IsMinOn (populationRisk μ (centered f r j)) (I j) (p j) := by
  classical
  apply isMinOn_iff.mpr
  intro v hv
  let x := Function.update p j (⟨v,hv⟩ : I j)
  have hh := isMinOn_iff.mp hp (ambient x) (show ambient x∈domain I from fun i ↦ (x i).2)
  rw [risk_split f r x h₀ (fun i ↦ hi i _),risk_split f r p h₀ (fun i ↦ hi i _)] at hh
  have hd : (∑ i,populationRisk μ (centered f r i) (x i)) -
      ∑ i,populationRisk μ (centered f r i) (p i) =
      populationRisk μ (centered f r j) v - populationRisk μ (centered f r j) (p j) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single j ?_ (by simp)).trans ?_
    · intro i _ hij; simp [x,Function.update_of_ne hij]
    · simp [x]
  linarith

end LastIterate.Scalar.Product
