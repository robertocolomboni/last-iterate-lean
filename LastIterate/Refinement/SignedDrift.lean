module
public import LastIterate.Refinement.Moreau
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open MeasureTheory ProbabilityTheory Set Filter Real
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
  {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n : ℕ}
  {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem feasible_moreau_measurable (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    {a : ℝ} (ha : 0<a) : Measurable (fun x : H ↦ moreau o a ha x) := by
  let U := o.feasibleOrbit ha 1
  have hU : Measurable U := o.feasibleOrbit_measurable ha 1
  have hF := (continuousOn_iff_continuous_domRestrict.mp (p.lipschitzOnWith (by norm_num)).continuousOn).measurable
  have hD := ((o.proxDisplacement_lipschitz ha).continuous.measurable.comp (show Measurable ((↑) : H → E) from measurable_subtype_coe)).pow_const (2:ℕ)
  exact (hF.comp hU).add (hD.div_const _)

theorem run_moreau_integrable (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {k : ℕ} (hk : k≤n) {a : ℝ} (ha : 0<a) : Integrable (fun w ↦ moreau o a ha (W k w)) P := by
  let F := populationRisk μ loss
  have hL (x) (hx : x∈H) (y) (hy : y∈H) : |F x-F y|≤‖x-y‖ := by simpa [F] using p.abs_risk_sub_le hx hy
  have hm := (feasible_moreau_measurable p o ha).comp ((run.adapted k hk).mono (run.filtration.le k) le_rfl)
  apply (integrable_const (|F x₀|+k*η+a)).mono' hm.aestronglyMeasurable
  filter_upwards [run.initial,run.steps] with w h₀ hs
  have hdist := hs.from_start hη.le (by norm_num) (fun i _ ↦ (W i w).2) hk
  rw [h₀,mul_one] at hdist
  have hb := (hL _ (W k w).2 _ x₀.2).trans hdist
  have he := moreau_gap o hL ha (W k w).2
  change F (W k w)-a≤moreau o a ha (W k w) ∧ moreau o a ha (W k w)≤F (W k w) at he
  change ‖moreau o a ha (W k w)‖≤_
  rw [Real.norm_eq_abs,abs_le]
  rcases abs_le.mp hb with ⟨hl,hu⟩
  constructor <;> linarith only [hl,hu,he.1,he.2,abs_nonneg (F x₀),le_abs_self (F x₀),neg_le_abs (F x₀),ha.le]

/-- In eta-spatial units the unit-step source formula is exactly recovered
by dividing both sides by eta: A_v = r_(eta*v)^2/(eta^2*v). -/
theorem conditional_signed_drift (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (i : Fin n) {v : ℝ} (hv : 1<v) :
    let a := η*v
    let b := η*(v-1)
    let ha : 0<a := by positivity [show 0<v by linarith]
    let hb : 0<b := by positivity [show 0<v-1 by linarith]
    ∀ᵐ w ∂P, P[fun u ↦ moreau o b hb (W (i.val+1) u) | run.filtration i.val] w-moreau o a ha (W i.val w) ≤
      η*(1-(o.proxDisplacement a (W i.val w))^2/(η^2*v))/(2*(v-1)) := by
  intro a b ha hb
  let G := run.filtration i.val
  let := mΩ
  let F := populationRisk μ loss
  let U := (o.feasibleOrbit ha 1) ∘ (W i.val)
  have hm : G≤mΩ := run.filtration.le _
  have hW : Measurable[G] (W i.val) := run.adapted _ i.isLt.le
  have hU : Measurable[G] U := (o.feasibleOrbit_measurable ha 1).comp hW
  let D w := F (W i.val w)-F (U w)
  let B w := loss (W i.val w) (z i.val w)-loss (U w) (z i.val w)
  let Q w := o.proxDisplacement a (W i.val w)
  let old w := moreau o a ha (W i.val w)
  let new w := moreau o b hb (W (i.val+1) w)
  let drift w := η*(1-(Q w)^2/(η^2*v))/(2*(v-1))
  have hL (x) (hx : x∈H) (y) (hy : y∈H) : |F x-F y|≤‖x-y‖ := by simpa [F] using p.abs_risk_sub_le hx hy
  have hQ (w) : Q w ≤ a := prox_cap o hL ha (W i.val w).2
  have hQ0 (w) : 0≤Q w := by dsimp [Q]; rw [o.proxDisplacement_eq ha]; positivity
  have hQu (w) : ‖(W i.val w:E)-(U w:E)‖=Q w := (o.proxDisplacement_eq ha _).symm
  have hN := p.predictable_comparison_centered (by norm_num) hm (W i.val) U hW hU (run.observed i)
    (run.fresh_indep i) (run.law i) (.of_forall fun w ↦ (hQu w).trans_le (hQ w))
  change Integrable (D-B) P ∧ P[D-B | G]=ᵐ[P] 0 at hN
  have hQi : Measurable[G] Q := (o.proxDisplacement_lipschitz ha).continuous.measurable.comp (measurable_subtype_coe.comp hW)
  have hQ2i : Integrable (fun w ↦ (Q w)^2) P := by
    apply (integrable_const (a^2)).mono' ((hQi.mono hm le_rfl).pow_const (2:ℕ)).aestronglyMeasurable
    exact .of_forall fun w ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hQ0 w) (hQ w) 2
  have hdi : Integrable drift P := (((integrable_const 1).sub (hQ2i.div_const (η^2*v))).const_mul η).div_const _
  have hdm : Measurable[G] drift :=
    ((measurable_const (a:=η)).mul (measurable_const.sub ((hQi.pow_const (2:ℕ)).div_const (η^2*v)))).div_const _
  have hoi : Integrable old P := run_moreau_integrable run p o hη i.isLt.le ha
  have hom : Measurable[G] old := (feasible_moreau_measurable p o ha).comp hW
  have hni : Integrable new P := run_moreau_integrable run p o hη i.isLt hb
  let c := (v-1)⁻¹
  have hpath : new ≤ᵐ[P] (old+drift)+c • (D-B) := by
    filter_upwards [run.steps] with w hs
    have hstep (u) (hu : u∈H) := hs i.val i.isLt u hu
    simp only [one_pow,mul_one] at hstep
    have h := signed_drift_pathwise o (f:=fun x ↦ loss x (z i.val w)) (x':=(W (i.val+1) w:E)) (W i.val w).2 hη hv hstep
    change new w ≤old w + drift w +c*((D-B) w)
    change new w ≤ old w+drift w+((D-B) w)/(v-1) at h
    rwa [div_eq_inv_mul] at h
  have hmono := condExp_mono (m:=G) hni ((hoi.add hdi).add (hN.1.smul c)) hpath
  have hpass := condExp_of_stronglyMeasurable hm (hom.add hdm).stronglyMeasurable (hoi.add hdi)
  filter_upwards [hmono,condExp_add (hoi.add hdi) (hN.1.smul c) G,condExp_smul (μ:=P) c (D-B) G,hN.2] with w hw he hs hz
  change P[new | G] w - old w ≤ drift w
  rw [he,Pi.add_apply,hpass,hs,Pi.smul_apply,hz,Pi.zero_apply,smul_zero,add_zero,Pi.add_apply] at hw
  linarith only [hw]
end LastIterate.Refinement
