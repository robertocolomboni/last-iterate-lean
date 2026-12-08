module
public import LastIterate.OraclePanel.Data
public import LastIterate.OraclePanel.SamplePacket
/-! The original sample-loss model satisfies the alternative packet and
forecast contracts on its actual filtration (no replacement process). -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set MeasureTheory ProbabilityTheory Panel Signs Filter Real
open scoped RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {d k n : ℕ} {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ}
    {η : ℝ} {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {S : ℕ → Ω → Z}

theorem sample_forecast (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W S)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (hdiam : ∀ x y:H,‖(x:RowVector d)-y‖≤2) {j : ℕ} (hj : j≤n) :
    ForecastCompare P run.filtration W o hη n j 2 := by
  let q ω := o.feasibleOrbit hη j (W (n-j) ω)
  let f i (v : Ω × Z) := -panelLossDiff μ loss (W (n-j+i) v.1) (q v.1) v.2
  have hq : Measurable[run.filtration (n-j)] q := (o.feasibleOrbit_measurable hη j).comp (run.adapted _ (Nat.sub_le ..))
  have hm i (hi:i<j) : Measurable[(run.filtration (n-j+i)).prod mZ] (f i) := by
    have hu := hq.mono (run.filtration.mono (Nat.le_add_right (n-j) i)) le_rfl
    have hW := run.adapted (n-j+i) (by omega)
    have hF := obj_meas o
    exact (((p.joint_measurable.comp ((hW.comp measurable_fst).prodMk measurable_snd)).sub
      (p.joint_measurable.comp ((hu.comp measurable_fst).prodMk measurable_snd))).sub
      (((hF.comp hW).sub (hF.comp hu)).comp measurable_fst)).neg
  let ξ i ω := f i (ω,S (n-j+i) ω)
  have hξ i (hi:i<j) : Measurable[run.filtration (n-j+i+1)] (ξ i) := by
    have hid : @Measurable Ω Ω (run.filtration (n-j+i+1)) (run.filtration (n-j+i)) id :=
      measurable_iff_comap_le.mpr (by simpa using run.filtration.mono (Nat.le_succ (n-j+i)))
    exact (hm i hi).comp (hid.prodMk (run.sample_measurable_succ ⟨n-j+i,by omega⟩))
  have hb i ω : |ξ i ω|≤2*‖(W (n-j+i) ω:RowVector d)-q ω‖ := by
    dsimp only [ξ,f];rw [abs_neg];exact panelLossDiff_abs_le p _ _ _
  refine ⟨ξ,hξ,?_,fun i _ ↦ .of_forall (hb i),?_⟩
  · intro i hi
    let l : Fin n := ⟨n-j+i,by omega⟩
    have hiξ : Integrable (ξ i) P := Integrable.of_bound ((hξ i hi).mono (run.filtration.le _) le_rfl).aestronglyMeasurable 4
      (.of_forall fun ω ↦ (hb i ω).trans (by linarith only [hdiam (W (n-j+i) ω) (q ω)]))
    exact (condExp_fresh_sample (run.filtration.le _) (run.observed l) (run.fresh_indep l) (run.law l) (hm i hi) hiξ).trans
      (.of_forall fun ω ↦ by dsimp only [f]; rw [integral_neg,panelLossDiff_integral p,neg_zero];rfl)
  · filter_upwards [run.steps] with ω hw
    intro i hi q'
    have hstep := hw (n-j+i) (by omega) (q ω) (q ω).2
    simp only [one_pow,mul_one] at hstep
    change _ ≤ _+η^2+2*η*(-panelLossDiff μ loss _ (q ω) _)
    unfold panelLossDiff
    change 2*η*(_-populationRisk μ loss (q ω))≤_
    linarith only [hstep]

theorem sample_coupling (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W S)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (hc : IsClosed H) (hb : Bornology.IsBounded H) (hcv : Convex ℝ H)
    {J : ℕ} (hJ : J≤n) (I : Set Ω) (w : Fin k → Ω → H)
    (hw : ∀ i,Measurable[run.filtration (n-J)] (w i)) :
    ∃ (T : Type) (_ : MeasurableSpace T) (U : Ω → T) (κ : Kernel T (Packet d k)),
      IsMarkovKernel κ ∧ ∃ g b X, Coupling P run.filtration W o hη n J I w g b X U κ := by
  classical
  obtain ⟨A,pick,h,hp,hh,hsub,hplane⟩ := panel_tangent p hcv hc hb hη
  let T := A × (Fin k → H)
  let v (a : T) : H := a.1.val
  let u (j : Fin k) (a : T) := a.2 j
  let slope (a : T) := h a.1
  have hv : Measurable v := measurable_subtype_coe.comp measurable_fst
  have hu j : Measurable (u j) := (measurable_pi_apply j).comp measurable_snd
  have hhjoint : Measurable (Function.uncurry h) := measurable_from_prod_countable_right hh
  have hs : Measurable (Function.uncurry slope) := hhjoint.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let q ω := o.feasibleOrbit hη J (W (n-J) ω)
  let U (ω : Ω) : T := (pick (q ω),fun j ↦ w j ω)
  have hlist : Measurable[run.filtration (n-J)] (fun ω j ↦ w j ω) := by
    let := run.filtration (n-J)
    exact measurable_pi_iff.mpr hw
  have hU : Measurable[run.filtration (n-J)] U := (hp.comp ((o.feasibleOrbit_measurable hη J).comp
    (run.adapted _ (Nat.sub_le ..)))).prodMk hlist
  let κ := imageKernel μ _ (samplePacket_measurable p hv hu hs)
  let g (ω : Ω) := ∫ z,slope (U ω) z ∂μ
  let b ω := populationRisk μ loss (v (U ω))-⟪(v (U ω):RowVector d),g ω⟫
  let X t ω := samplePacket loss v u slope (U ω) (S t ω)
  have hg : Measurable[run.filtration (n-J)] g := hs.stronglyMeasurable.integral_prod_right'.measurable.comp hU
  have hsup a z : RelativeSupport H (fun y ↦ loss y z) (v a) (slope a z) := (hsub a.1 z).2
  have hcap a z : ‖slope a z‖≤1 := (hsub a.1 z).1
  have hhist (i : ℕ) (hi:i<J) := samplePacket_history run p hv hu hs hU
    (⟨n-J+i,by omega⟩ : Fin n) (Nat.le_add_right ..)
  refine ⟨T,inferInstance,U,κ,inferInstance,g,b,X,hw,hg,
    ((obj_meas o).comp (hv.comp hU)).sub ((measurable_subtype_coe.comp (hv.comp hU)).inner hg),
    hU,fun i hi ↦ (hhist i hi).1,fun i hi ↦ (hhist i hi).2,?_,
    fun i _ ↦ .of_forall fun ω ↦ hcap (U ω) (S (n-J+i) ω),?_,?_⟩
  · apply Eventually.of_forall; intro ω
    convert samplePacket_law p hv hu hs hcap hsup (U ω) using 1
    funext j
    dsimp only [meanSlacks,b,g,u,U,v]
    rw [inner_sub_right,real_inner_comm (∫ z, _ ∂μ)];rw [real_inner_comm (∫ z, _ ∂μ)]
    ring
  · apply Eventually.of_forall; intro ω _ y hy q'
    have H₁ := (hplane (q ω)).2 y hy
    have he : b ω+⟪y,g ω⟫=populationRisk μ loss (v (U ω))+⟪g ω,y-v (U ω)⟫ := by
      dsimp only [b]
      rw [inner_sub_right]
      linarith only [real_inner_comm (g ω) y,real_inner_comm (g ω) (v (U ω):RowVector d)]
    rw [he];exact H₁
  · filter_upwards [samplePacket_update run hη.le hsup U (w:=u)] with ω hh'
    exact fun _ t _ ht j ↦ hh' t ht j

end LastIterate.OraclePanel
