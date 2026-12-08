module
public import LastIterate.Tuned
public import Mathlib.Probability.UniformOn
import all LastIterate.PopulationRisk

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.


 -/
@[expose] public section
namespace LastIterate.FiniteSum
open Set Real MeasureTheory ProbabilityTheory Signs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : Set E} {G : ℝ} {k : ℕ}
noncomputable abbrev uniform (k : ℕ) := uniformOn (univ : Set (Fin k))
noncomputable def average (f : E → Fin k → ℝ) (x : E) := (∑ i, f x i)/k
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem risk_eq_average (hk : 0<k) (f : E → Fin k → ℝ) :
    populationRisk (uniform k) f = average f := by
  let : NeZero k := ⟨hk.ne'⟩
  funext x
  rw [populationRisk,integral_fintype Integrable.of_finite]
  simp [uniform,Measure.real,uniformOn_univ,average,div_eq_inv_mul,Finset.mul_sum]

theorem of_components {f : E → Fin k → ℝ} (hk : 0<k) (ha : H.Nonempty)
    (hc : ∀ i, ConvexOn ℝ H (fun x ↦ f x i))
    (hl : ∀ i, LipschitzOnWith G.toNNReal (fun x ↦ f x i) H) (hG : 0≤G) :
    PopulationLossOn H (uniform k) f G := by
  let : NeZero k := ⟨hk.ne'⟩
  refine ⟨measurable_from_prod_countable_left (fun i ↦ (hl i).continuousOn.domRestrict.measurable), hc,?_,?_⟩
  · intro x hx y hy i
    simpa only [dist_eq_norm,Real.norm_eq_abs,Real.coe_toNNReal G hG] using
      (lipschitzOnWith_iff_dist_le_mul.mp (hl i) x hx y hy)
  · obtain ⟨a,ha⟩ := ha
    exact ⟨a,ha,Integrable.of_finite⟩

theorem empirical {Z : Type*} {loss : E → Z → ℝ} (z : Fin k → Z) (hk : 0<k) (hG : 0≤G)
    (ha : H.Nonempty) (hc : ∀ b, ConvexOn ℝ H (fun x ↦ loss x b))
    (hl : ∀ b, LipschitzOnWith G.toNNReal (fun x ↦ loss x b) H) :
    ConvexOn ℝ H (fun x ↦ (∑ i,loss x (z i))/k) ∧
    LipschitzOnWith G.toNNReal (fun x ↦ (∑ i,loss x (z i))/k) H := by
  let : NeZero k := ⟨hk.ne'⟩
  let f := fun x i ↦ loss x (z i)
  have p := of_components (f:=f) hk ha (fun i ↦ hc (z i)) (fun i ↦ hl (z i)) hG
  have hH := (hc (z ⟨0,hk⟩)).1
  change ConvexOn ℝ H (average f) ∧ LipschitzOnWith G.toNNReal (average f) H
  rw [← risk_eq_average hk f]
  exact ⟨p.convexOn hH,p.lipschitzOnWith hG⟩

universe v
/-- The constant depends only on d, not on k, the horizon, or the chosen
components. The integral has the excess of the actual finite average. -/
theorem uniform_tuned {d : ℕ} (hd : 0<d) : ∃ K : ℝ,0<K ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} [NeZero k]
      {H : Set (RowVector d)} {f : RowVector d → Fin k → ℝ} {G D η : ℝ} {seed : InitialInformation Ω}
      {W : ℕ → Ω → H} {z : ℕ → Ω → Fin k} {x₀ : H},
      FiniteSampleRun P (uniform k) H f η G n x₀ seed W z →
      (∀ i, ConvexOn ℝ H (fun x ↦ f x i)) → (∀ i, LipschitzOnWith G.toNNReal (fun x ↦ f x i) H) →
      0<D → 0<G → Convex ℝ H → IsClosed H → (∃ a∈H,IsMinOn (average f) H a) →
      Metric.infDist (x₀:RowVector d) (H ∩ average f ⁻¹' {sInf ((average f) '' H)}) ≤ D →
      0<n → η=D/(G*sqrt n) →
      (∫ ω, (average f (W n ω) - sInf ((average f) '' H)) ∂P) ≤ K*(D*G/sqrt n) := by
  obtain ⟨K,hK,ht⟩ := last_iterate_tuned.{0,v} hd
  refine ⟨K,hK,?_⟩
  intro Ω _ P _ n k _ H f G D η seed W z x₀ run hc hl hD hG hH hclosed ha hinit hn hη
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have he := risk_eq_average hk f
  have pl := of_components (f:=f) hk ⟨x₀,x₀.2⟩ hc hl hG.le
  have ha' : ∃ a∈H,IsMinOn (populationRisk (uniform k) f) H a := he ▸ ha
  have hi' : Metric.infDist (x₀:RowVector d) (riskMinimizers H (uniform k) f) ≤ D := by
    simpa only [riskMinimizers,optimalRisk,he] using hinit
  simpa only [excessRisk,optimalRisk,he] using (ht run pl hD hG hH hclosed ha' hi' hn).1 hη
end LastIterate.FiniteSum
