module
public import LastIterate.Spectral.BallSuffices

/-! A compact restarted window can be supplied to a finite-run lemma with
a deterministic initialization. Take a radius that contains the original
prefix almost surely. Before the restart retain that prefix (projecting
on the null exceptional histories); from the restart onward use the actual
window and its proved one-step inequalities. No new samples or seed are
introduced by this completion. -/
public section
namespace LastIterate.Spectral.Ball
open Set Metric MeasureTheory ProbabilityTheory Filter Refinement
variable {d n : ℕ} {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η R : ℝ}
    {seed : InitialInformation Ω} {x₀ : H} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}
    {s h l : ℕ} {expected : Ω → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem complete_window (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (C : CompactWindow P μ H loss η R s h l W z run.filtration expected)
    (hη : 0<η) (hn : s+(h+l)≤n) (hr : ‖(x₀:Euc d)‖≤R)
    (hcap : ∀ᵐ w ∂P,∀ t≤s+(h+l),‖(W t w:Euc d)‖≤R) :
    let K := domain H R η (h+l)
    let D := scaleDomain C.a K
    ∃ (x : D) (X : ℕ → Ω → D)
      (r : FiniteSampleRun P μ D (lossUnits C.a loss) (η/C.a) 1 (s+(h+l)) x seed X z),
      (∀ t w,(X (s+t) w:Euc d)=C.a⁻¹ • (C.Y t w:Euc d)) ∧
      (∀ t≤s+(h+l),r.filtration t=run.filtration t) := by
  classical
  intro K D
  have hK : IsClosed K := C.q.closed
  have hc : Convex ℝ K := C.q.convex.1
  have hk : K.Nonempty := C.q.nonempty
  let π := Localization.project hK hc hk
  have hsub (y : H) (hy : ‖(y:Euc d)‖≤R) : (y:Euc d)∈K := by
    refine ⟨y.2,?_⟩
    rw [mem_closedBall,dist_zero_right]
    exact hy.trans (le_add_of_nonneg_right (by positivity : 0≤2*((h+l:ℕ):ℝ)*η))
  let x : K := ⟨x₀,hsub x₀ hr⟩
  let Y (t : ℕ) (w : Ω) : K := if t<s then π (W t w) else C.Y (t-s) w
  let X (t : ℕ) (w : Ω) : D := scalePoint C.pos (Y t w)
  have hY t w : Y (s+t) w=C.Y t w := by
    simp [Y,show ¬s+t<s by omega]
  have hX t w : (X (s+t) w:Euc d)=C.a⁻¹ • (C.Y t w:Euc d) := by
    simp only [X,scalePoint,hY]
  have hy : ∀ᵐ w ∂P,∀ t≤s+(h+l),(Y t w:Euc d)=W t w := by
    filter_upwards [hcap,C.agrees] with w hw ha
    intro t ht
    by_cases hts : t<s
    · simp only [Y,ite_eq_left hts]
      exact Localization.project_fixed hK hc hk (hsub (W t w) (hw t ht))
    · have hs : s≤t := le_of_not_gt hts
      have hx := ha (show w∈event W s R from hw s (by omega)) (t-s) (by omega)
      simpa only [Y,ite_eq_right hts,Nat.add_sub_of_le hs] using hx
  have hx₀ : ∀ᵐ w ∂P,X 0 w=scalePoint C.pos x := by
    filter_upwards [hy,run.initial] with w hw hinit
    have h : Y 0 w=x := Subtype.ext (by rw [hw 0 (by omega),hinit])
    simp only [X,h]
  have hXm t (ht : t≤s+(h+l)) : Measurable[run.filtration t] (X t) := by
    have hP : Measurable π := (Localization.project_continuous hK hc hk).measurable
    have hS : Measurable (scalePoint (H:=K) C.pos) :=
      ((continuous_const_smul C.a⁻¹).comp continuous_subtype_val).measurable.subtype_mk
    apply hS.comp
    by_cases hts : t<s
    · simp only [Y,ite_eq_left hts]
      change Measurable[run.filtration t] (π ∘ Subtype.val ∘ W t)
      have hw : Measurable[run.filtration t] (W t) := run.adapted t (ht.trans hn)
      exact hP.comp (measurable_subtype_coe.comp hw)
    · simp only [Y,ite_eq_right hts]
      have hw := C.adapted (t-s) (by omega)
      rw [Nat.add_sub_of_le (le_of_not_gt hts)] at hw
      exact hw
  let pr := prefix_run run hn
  have hsteps : ∀ᵐ w ∂P,HasSteps D (fun i ↦ (X i w:Euc d))
      (fun i v ↦ lossUnits C.a loss v (z i w)) (η/C.a) 1 (s+(h+l)) := by
    filter_upwards [hy,run.steps,C.steps] with w hyw hrun hwin
    have hb : HasSteps K (fun i ↦ (Y i w:Euc d)) (fun i v ↦ loss v (z i w)) η 1 s := by
      intro i hi u hu
      change 2*η*(loss (Y i w) (z i w)-loss u (z i w)) ≤
        ‖(Y i w:Euc d)-u‖^2-‖(Y (i+1) w:Euc d)-u‖^2+η^2*1^2
      rw [hyw i (by omega),hyw (i+1) (by omega)]
      exact hrun i (by omega) u hu.1
    have hs := scale_steps C.pos hb
    intro i hi u hu
    by_cases his : i<s
    · exact hs i his u hu
    · have he := hwin (i-s) (by omega) u hu
      have ha : s+(i-s)=i := Nat.add_sub_of_le (le_of_not_gt his)
      have hb : s+(i-s+1)=i+1 := by omega
      simpa only [← hX (i-s) w,← hX (i-s+1) w,ha,hb] using he
  refine ⟨scalePoint C.pos x,X,⟨pr.seed_le,pr.observed,pr.iid_independent,pr.law,
    pr.seed_independent,hx₀,?_,hsteps⟩,hX,?_⟩
  · intro t ht
    rw [prefix_history hn ht]
    exact hXm t ht
  · intro t ht
    exact prefix_history hn ht

end LastIterate.Spectral.Ball
