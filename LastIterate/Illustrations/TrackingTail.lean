module
public import LastIterate.Tracking.Window
/-! Physical tracking in the introduction has scale eta G sqrt k. Divide the loss by
G only, leaving the random states, sample, filtration and comparison orbit untouched. -/
public section
namespace LastIterate.Illustrations
open Set MeasureTheory
variable {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {H : Set E} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
  {loss : E → Z → ℝ} {η G : ℝ} {seed : InitialInformation Ω} {x₀ : H}
  {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {n : ℕ}

theorem physical_tracking_window (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (hG : 0<G) {b : ℝ} (hb : 4≤b) {s k : ℕ} (hk : 0<k) (hn : s+k≤n) :
    P[({ω | ∃ j≤k,b*(η*G)*Real.sqrt k≤‖(W (s+j) ω:E)-o.feasibleOrbit hη j (W s ω)‖}.indicator
      (fun _ ↦ (1:ℝ))) | run.filtration s]≤ᵐ[P] fun _ ↦ Real.exp (-(9/512)*b^2) := by
  let L (w : E) (y : Z) := loss w y/G
  have p' : PopulationLossOn H μ L 1 := by
    refine ⟨p.joint_measurable.div_const _,fun y ↦ ⟨o.convex.1,?_⟩,?_,⟨x₀,x₀.2,(p.integrable x₀.2).div_const _⟩⟩
    · intro x hx y' hy a b ha hb hab
      change loss (a•x+b•y') y/G≤a*(loss x y/G)+b*(loss y' y/G)
      calc _ ≤ (a*loss x y+b*loss y' y)/G := (div_le_div_iff_of_pos_right hG).mpr ((p.sample_convex y).2 hx hy ha hb hab)
           _ = _ := by ring
    · intro x hx y hy zz
      change |loss x zz/G-loss y zz/G|≤1*‖x-y‖
      rw [←sub_div,abs_div,abs_of_pos hG,one_mul,div_le_iff₀ hG,mul_comm]
      exact p.sample_lipschitz x hx y hy zz
  have run' : FiniteSampleRun P μ H L (η*G) 1 n x₀ seed W z := by
    refine ⟨run.seed_le,run.observed,run.iid_independent,run.law,run.seed_independent,run.initial,run.adapted,?_⟩
    filter_upwards [run.steps] with ω ht
    intro i hi y hy
    have hv := ht i hi y hy
    change 2*(η*G)*(loss (W i ω) (z i ω)/G-loss y (z i ω)/G)≤_+(η*G)^2*1^2
    rw [←sub_div,show ∀ a : ℝ,2*(η*G)*(a/G)=(2*η)*a from fun a ↦ by field_simp,mul_pow,one_pow,mul_one]
    exact hv
  let o' := p'.proxObjective zero_le_one o.convex.1 o.closed
  have hτ := mul_pos hη hG
  have pop (v : E) : populationRisk μ L v=populationRisk μ loss v/G := integral_div ..
  have hprox (w : E) : o'.prox (η*G) hτ w=o.prox η hη w := by
    apply (o'.prox_spec hτ w).unique _ hτ o'.convex
    have hp := o.prox_spec hη w
    refine ⟨hp.1,isMinOn_iff.mpr ?_⟩
    intro y hy
    have hh := (div_le_div_iff_of_pos_right hG).mpr (isMinOn_iff.mp hp.2 y hy)
    change populationRisk μ L _+_≤populationRisk μ L y+_
    rw [pop,pop]
    convert hh using 1 <;> ring
  have he (i : ℕ) (w : H) : (o'.feasibleOrbit hτ i w:E)=o.feasibleOrbit hη i w := by
    change o'.orbit (η*G) hτ w i=o.orbit η hη w i
    induction i with
    | zero => rfl
    | succ i hi => rw [ProxObjective.orbit_succ,ProxObjective.orbit_succ,hprox,hi]
  have ht := run'.tracking_fixed_window p' o' hτ hb hk hn
  have hfil : run'.filtration s=run.filtration s := by rfl
  simpa only [hfil,trackingEvent,he] using ht

end LastIterate.Illustrations
