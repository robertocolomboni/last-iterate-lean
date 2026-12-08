module
public import LastIterate.Main
/-! Normalize only loss, not space, on the general closed domain of the
spectral corollary. The trajectory and the population minimizers do not
change, while the proximal step in the unit-slope contract is eta G. -/
@[expose] public section
namespace LastIterate.Spectral
open Set Real MeasureTheory ProbabilityTheory Signs
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {d n : ℕ}
  {H : Set (RowVector d)} {μ : Measure Z} {loss : RowVector d → Z → ℝ}
  {G η : ℝ} {P : Measure Ω} {seed : InitialInformation Ω} {W : ℕ → Ω → H}
  {z : ℕ → Ω → Z} {x₀ : H}
noncomputable def unitLoss {E Z : Type*} (G : ℝ) (f : E → Z → ℝ) (v : E) (z : Z) := f v z/G
theorem unit_population (p : PopulationLossOn H μ loss G) (hG : 0<G) :
    PopulationLossOn H μ (unitLoss G loss) 1 := by
  refine ⟨p.joint_measurable.div_const G,fun z ↦ ⟨(p.sample_convex z).1,?_⟩,?_,?_⟩
  · intro x hx y hy a b ha hb he;have hh := (p.sample_convex z).2 hx hy ha hb he
    change loss (a•x+b•y) z/G≤a*(loss x z/G)+b*(loss y z/G)
    exact (div_le_div_of_nonneg_right hh hG.le).trans_eq (by change (a*loss x z+b*loss y z)/G=_;ring)
  · intro x hx y hy z
    change |loss x z/G-loss y z/G| ≤ _
    rw [← sub_div,abs_div,abs_of_pos hG,one_mul,div_le_iff₀ hG,mul_comm]
    exact p.sample_lipschitz x hx y hy z
  · obtain ⟨a,ha,hi⟩ := p.anchor;exact ⟨a,ha,hi.div_const _⟩

theorem unit_run (r : FiniteSampleRun P μ H loss η G n x₀ seed W z) (hG : 0<G) :
    FiniteSampleRun P μ H (unitLoss G loss) (η*G) 1 n x₀ seed W z := by
  refine ⟨r.seed_le,r.observed,r.iid_independent,r.law,r.seed_independent,r.initial,r.adapted,?_⟩
  filter_upwards [r.steps] with w hw;intro i hi v hv
  have hh := hw i hi v hv
  change 2*(η*G)*(loss (W i w) (z i w)/G-loss v (z i w)/G)≤_
  rw [←sub_div,show 2*(η*G)*((loss (W i w) (z i w)-loss v (z i w))/G)=
    2*η*(loss (W i w) (z i w)-loss v (z i w)) by field_simp]
  exact hh.trans_eq (by ring)
theorem unit_risk (x : RowVector d) : populationRisk μ (unitLoss G loss) x=populationRisk μ loss x/G :=
  integral_div ..
theorem unit_minimizers (hG : 0<G) (ha : ∃ u∈H,IsMinOn (populationRisk μ loss) H u) :
    (∃ u∈H,IsMinOn (populationRisk μ (unitLoss G loss)) H u) ∧
    optimalRisk H μ (unitLoss G loss)=optimalRisk H μ loss/G ∧
    riskMinimizers H μ (unitLoss G loss)=riskMinimizers H μ loss := by
  obtain ⟨u,hu,hm⟩ := ha
  have hs : IsMinOn (populationRisk μ (unitLoss G loss)) H u := isMinOn_iff.mpr (fun v hv ↦ by
    rw [unit_risk,unit_risk];exact div_le_div_of_nonneg_right (isMinOn_iff.mp hm v hv) hG.le)
  have he : optimalRisk H μ (unitLoss G loss)=optimalRisk H μ loss/G := by
    rw [optimalRisk_eq_of_min hu hs,optimalRisk_eq_of_min hu hm,unit_risk]
  refine ⟨⟨u,hu,hs⟩,he,?_⟩;ext x
  change (x∈H ∧ populationRisk μ (unitLoss G loss) x=optimalRisk H μ (unitLoss G loss)) ↔
    x∈H ∧ populationRisk μ loss x=optimalRisk H μ loss
  rw [he,unit_risk,div_left_inj₀ hG.ne']
end LastIterate.Spectral
