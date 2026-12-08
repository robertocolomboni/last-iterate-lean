module
public import LastIterate.Spectral.BallReduction

/-! Logical sufficiency with the original deterministic-start run contract.
A single sufficiently large deterministic radius covers the entire prefix
almost surely, so the auxiliary full run has the very same initial state,
seed, histories and samples. No stochastic theorem is invoked. -/
@[expose] public section
namespace LastIterate.Spectral.Ball
open Set Metric MeasureTheory ProbabilityTheory Filter Refinement
variable {d n : ℕ} {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η a : ℝ}
    {seed : InitialInformation Ω} {x₀ : H} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}

noncomputable def scalePoint (ha : 0<a) (x : H) : scaleDomain a H :=
  ⟨a⁻¹ • (x:Euc d),by simp [scaleDomain,smul_smul,ha.ne']⟩

theorem envelope_congr {F F' : Euc d → ℝ} (he : F=F') (o : ProxObjective H F) (q : ProxObjective H F')
    (x : Euc d) (b : ℝ) : envelopeAt o x b=envelopeAt q x b := by subst F';rfl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem scale_run (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (ha : 0<a) :
    FiniteSampleRun P μ (scaleDomain a H) (lossUnits a loss) (η/a) 1 n
      (scalePoint ha x₀) seed (fun t ↦ scalePoint ha ∘ W t) z := by
  have hm : Measurable (scalePoint (H:=H) ha) :=
    ((continuous_const_smul a⁻¹).comp continuous_subtype_val).measurable.subtype_mk
  exact ⟨run.seed_le,run.observed,run.iid_independent,run.law,run.seed_independent,
    run.initial.mono (fun _ h ↦ congrArg (scalePoint ha) h),fun t ht ↦ hm.comp (run.adapted t ht),
    run.steps.mono (fun _ h ↦ scale_steps ha h)⟩

omit [IsProbabilityMeasure P] in
theorem compact_suffices (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    {s h l : ℕ} (hl : 0<l) (hn : s+h≤n) (B : ℝ)
    (compact_bound : ∀ (D : Set (Euc d)) (L : Euc d → Z → ℝ) (θ : ℝ) (x : D) (X : ℕ → Ω → D)
      (r : FiniteSampleRun P μ D L θ 1 n x seed X z) (_ : PopulationLossOn D μ L 1)
      (q : ProxObjective D (populationRisk μ L)) (_ : 0<θ) (_ : IsCompact D)
      (_ : ∀ v∈D,∀ u∈D,‖v-u‖≤2),
      ∀ᵐ w ∂P, P[gapAt q θ (fun t u ↦ (X t u:Euc d)) s h l|r.filtration s] w≤θ*B) :
    ∀ᵐ w ∂P, P[gapAt o η (fun t u ↦ (W t u:Euc d)) s h l|run.filtration s] w≤η*B := by
  let k := h+l
  let R := ‖(x₀:Euc d)‖+n*η
  let K := domain H R η k
  let a := max 1 (R+2*(k:ℝ)*η)
  have ha : 0<a := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hC : Convex ℝ K := o.convex.1.inter (convex_closedBall _ _)
  have hK : IsClosed K := o.closed.inter isClosed_closedBall
  have ht₀ : (x₀:Euc d)∈K := by
    refine ⟨x₀.2,?_⟩
    rw [mem_closedBall,dist_zero_right]
    dsimp [R]
    linarith only [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) hη.le,mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hη.le]
  have pp := Localization.restrict_population p (show K⊆H from inter_subset_left) hC ⟨_,ht₀⟩
  let q := pp.proxObjective zero_le_one hC hK
  obtain ⟨Y,r,hy,-,-⟩ := Localization.localize_run run p zero_le_one hη inter_subset_left hK hC ht₀
  have hrad : ∀ᵐ w ∂P,∀i≤n,‖(W i w:Euc d)‖≤R := by
    filter_upwards [state_radius run hη (s:=0) (k:=n) (by omega),run.initial] with w hw hx
    intro i hi
    have hs := hw i hi
    simp only [Nat.zero_add,hx] at hs
    dsimp [R]
    linarith only [hs,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ)≤n) hη.le]
  have hst : ∀ᵐ w ∂P,∀t≤n,(Y t w:Euc d)=W t w := by
    filter_upwards [hrad] with w hw t ht
    apply hy
    intro i hi
    refine ⟨(W i w).2,?_⟩
    rw [mem_closedBall,dist_zero_right]
    linarith only [hw i (hi.trans ht),mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hη.le]
  have henv {x : Euc d} (hx : x∈H) (hr : ‖x‖≤R) {b : ℝ} (hb : 0<b) (hbk : b≤k*η) :
      envelopeAt q x b=envelopeAt o x b := by
    apply envelope_agrees o q inter_subset_left hb
    refine ⟨(o.prox_spec hb x).1,?_⟩
    have hprox := prox_travel p o hb hx
    have ht := norm_le_norm_add_norm_sub' (o.prox b hb x) x
    rw [norm_sub_rev] at hprox
    rw [mem_closedBall,dist_zero_right]
    linarith only [ht,hprox,hr,hbk,mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hη.le]
  let X := fun t ↦ scalePoint (H:=K) ha ∘ Y t
  let rn := scale_run r ha
  let qs : ProxObjective (scaleDomain a K) (populationRisk μ (lossUnits a loss)) :=
    risk_units a loss μ ▸ scaleObjective q ha
  have hk := normalized_ball (k:=k) o.closed ha (le_max_right 1 (R+2*(k:ℝ)*η))
  have hbound := compact_bound _ _ _ _ X rn (loss_units pp ha) qs (div_pos hη ha) hk.1 hk.2
  change ∀ᵐ w ∂P,P[gapAt qs (η/a) (fun t u ↦ (X t u:Euc d)) s h l|run.filtration s] w≤η/a*B at hbound
  let f := gapAt o η (fun t u ↦ (W t u:Euc d)) s h l
  have hscale {t : ℝ} (ht : 0<t) (x : Euc d) :
      envelopeAt qs (a⁻¹ • x) (t/a)=a⁻¹*envelopeAt q x t := by
    exact (envelope_congr (risk_units a loss μ) qs (scaleObjective q ha) _ _).trans (restored_value q ha ht x)
  have hel : gapAt qs (η/a) (fun t u ↦ (X t u:Euc d)) s h l=ᵐ[P] a⁻¹ • f := by
    filter_upwards [hst,hrad] with w hw hb
    change envelopeAt qs (a⁻¹ • (Y (s+h) w:Euc d)) (η/a*l)-
      envelopeAt qs (a⁻¹ • (Y s w:Euc d)) (η/a*((h:ℝ)+l))=a⁻¹*f w
    rw [show η/a*(l:ℝ)=η*l/a by ring,show η/a*((h:ℝ)+l)=η*((h:ℝ)+l)/a by ring,
      hscale (mul_pos hη (Nat.cast_pos.mpr hl)),hscale (mul_pos hη (by positivity)),hw (s+h) hn,hw s (by omega)]
    have h₁ : η*(l:ℝ)≤(k:ℝ)*η := by dsimp [k];push_cast;nlinarith only [mul_nonneg (Nat.cast_nonneg h : 0≤(h:ℝ)) hη.le]
    have h₂ : η*((h:ℝ)+l)≤(k:ℝ)*η := by dsimp [k];push_cast;rw [mul_comm]
    rw [henv (W _ w).2 (hb _ hn) (mul_pos hη (Nat.cast_pos.mpr hl)) h₁,
      henv (W _ w).2 (hb _ (by omega)) (mul_pos hη (by positivity)) h₂]
    exact (mul_sub ..).symm
  filter_upwards [hbound,condExp_congr_ae (m:=run.filtration s) hel,condExp_smul (μ:=P) a⁻¹ f (run.filtration s)] with w hw he hs
  rw [he,hs,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,div_mul_eq_mul_div] at hw
  exact (div_le_div_iff_of_pos_right ha).mp hw

end LastIterate.Spectral.Ball
