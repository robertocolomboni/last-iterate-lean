module
public import LastIterate.Scalar.Entrance
public import LastIterate.Scalar.StationaryTail
public import LastIterate.Scalar.Expected

/-! First visit plus independently initialized stationary comparison with
common future draws. No loss from counting the possible visit dates. -/
@[expose] public section
namespace LastIterate.Scalar
open MeasureTheory Set
open Real (exp)
variable {a b η G : ℝ} {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {loss : ℝ → Z → ℝ} {L : Z → ℝ}
namespace MomentLoss
variable (l : MomentLoss a b μ loss L)
include l

theorem projected_upper_tail {p top : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    (hη : 0<η) (hG : 0<G) (hb : ∀ z,L z≤G) (hwidth : 0<b-a) {n : ℕ} (hn : 0<n)
    (htop : ∀ x,x≤top) {r : ℝ} (hr : 0≤r) (k : ℕ) :
    (Chain.law μ n).real {z | (b-a)^2/(2*n*η)+(5/2)*η*G^2+r/n+6*k*(η*G^2) ≤
      rightGap μ loss p (Chain.run (l.map η p) n top z)} ≤ exp (-r^2/(2*n*((b-a)*G)^2))+(1/2:ℝ)^k := by
  let A := (b-a)^2/(2*n*η)+(5/2)*η*G^2+r/n
  let H := A+6*k*(η*G^2)
  let B := {x | H≤rightGap μ loss p x}
  have hm : MeasurableSet B := measurableSet_le measurable_const (l.continuous_gap p).measurable
  let g := B.indicator (fun _ ↦ (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hm
  have hmono : Monotone g := by
    intro x y h
    by_cases hx : x∈B
    · have hy : y∈B := le_trans (show H≤rightGap μ loss p x from hx) (l.monotone_gap hp h)
      simp only [g,indicator_of_mem hx,indicator_of_mem hy,le_refl]
    · rw [show g x=0 from indicator_of_notMem hx _]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hg01 (x) : 0≤g x ∧ g x≤1 := by by_cases hx : x∈B <;> simp [g,hx]
  have hgb (x) : ‖g x‖≤1 := (abs_of_nonneg (hg01 x).1).trans_le (hg01 x).2
  obtain ⟨u,hpu,hu,hmiss⟩ := l.entry_tail hp hη hG hb hwidth hn top htop hr
  obtain ⟨π,hπ,hfloor,hstat,htail⟩ := l.stationary_tail_exists hη hG hb hp hpu htop
  have hmass : π.real B ≤ (1/2:ℝ)^k := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top π _) (measure_mono_ae ?_)) (htail k)
    filter_upwards [hfloor] with y hy
    intro hyB
    change H≤rightGap μ loss p y at hyB
    rw [rightGap,max_eq_right (hpu.trans hy)] at hyB
    dsimp [H,A] at hyB
    linarith only [hu,hyB]
  have hc (x y : Ivl a b) (hxy : x≤y) (z : Z) : l.map η p x z ≤ l.map η u y z := by
    refine (l.map_monotone η p z hxy).trans ?_
    have h := upper_floor_max (η:=η) p u hpu (slice (l.lip z).continuousOn,η*L z,y)
    change _ ≤ upper u η _; rw [h]; exact le_max_right ..
  have hentry (x : Ivl a b) (hx : x∈Iic u) (j : ℕ) : Chain.mean μ (l.map η p) g j x ≤ (1/2:ℝ)^k := by
    have h := Chain.after_entry μ hg hmono hgb (l.map_measurable η p) (l.map_measurable η u) hc π hstat
      (hfloor.mono fun _ hy ↦ le_trans (show x≤u from hx) hy) j
    exact h.trans ((integral_indicator_one hm).le.trans hmass)
  have h := Chain.first_entry_bound μ hg hg01 (l.map_measurable η p) measurableSet_Iic
    (q:=(1/2:ℝ)^k) (by positivity) hentry n top
  have hrun : Measurable (Chain.run (l.map η p) n top) :=
    (Chain.run_meas (l.map_measurable η p) n).comp (measurable_const.prodMk measurable_id)
  have he : Chain.mean μ (l.map η p) g n top =
      (Chain.law μ n).real {z | H≤rightGap μ loss p (Chain.run (l.map η p) n top z)} :=
    integral_indicator_one (hrun hm)
  exact he ▸ h.trans (add_le_add hmiss le_rfl)

theorem learner_upper_tail {p top : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    (hη : 0<η) (hG : 0<G) (hb : ∀ z,L z≤G) (hwidth : 0<b-a) {n : ℕ} (hn : 0<n)
    (htop : ∀ x,x≤top) {r : ℝ} (hr : 0≤r) (k : ℕ)
    (W : Fin (n+1) → Ω → Ivl a b) (Y : Ω → Fin n → Z) (hY : MeasurePreserving Y P (Chain.law μ n))
    (hs : ∀ᵐ ω ∂P, ∀ i : Fin n, Allowed η (η*L (Y ω i)) (slice (l.lip (Y ω i)).continuousOn)
      (W i.castSucc ω) (W i.succ ω)) :
    P.real {ω | (b-a)^2/(2*n*η)+(5/2)*η*G^2+r/n+6*k*(η*G^2) ≤ rightGap μ loss p (W (Fin.last n) ω)} ≤
      exp (-r^2/(2*n*((b-a)*G)^2))+(1/2:ℝ)^k := by
  let h := (b-a)^2/(2*n*η)+(5/2)*η*G^2+r/n+6*k*(η*G^2)
  let U := Chain.run (l.map η p) n top
  let A := {z | h≤rightGap μ loss p (U z)}
  have hm : Measurable U := (Chain.run_meas (l.map_measurable η p) n).comp (measurable_const.prodMk measurable_id)
  have hA : MeasurableSet A := measurableSet_le measurable_const ((l.continuous_gap p).measurable.comp hm)
  have hsub : {ω | h≤rightGap μ loss p (W (Fin.last n) ω)} ≤ᵐ[P] (Y ⁻¹' A) :=
    hs.mono fun ω hstep hω ↦ le_trans hω (l.monotone_gap hp (l.path_le p top htop n (fun i ↦ W i ω) (Y ω) hstep))
  have hh := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
  rw [hY.measure_preimage hA.nullMeasurableSet] at hh
  exact hh.trans (l.projected_upper_tail hp hη hG hb hwidth hn htop hr k)

end MomentLoss
end LastIterate.Scalar
