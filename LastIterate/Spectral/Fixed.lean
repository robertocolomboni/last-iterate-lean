module
public import LastIterate.Spectral.Cancellation
public import LastIterate.Spectral.Padding
public import LastIterate.Spectral.BallComplete
/-! Entry-severity transfer at every original observed pair of dates,
including the virtual-horizon overflow case; hence the genuine
spectral fixed-date theorem with no forecast or moment hypothesis. -/
public section
namespace LastIterate.Spectral
open Real Set MeasureTheory Filter ProbabilityTheory Refinement
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem transfer_original (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) {s v j : ℕ} (hj : 0<j) (hjv : j≤v) (hn : s+(v-j)≤n) :
    ∀ᵐ w ∂P,P[severity o η W (s+(v-j)) j|run.filtration s] w≤transferC*(1+severity o η W s v w) := by
  by_cases hvir : s+v≤n
  · exact transfer_in_horizon run p o hη hj hjv hvir
  let r := s+v-n
  let ν := Padding.extraLaw μ r
  obtain ⟨seed',W',z',ext,hW,hF,-,-⟩ := Padding.exists_extension run p hη zero_le_one o.convex.1 o.closed r
  have hsev t l (ht : t≤n) : severity o η W' t l=severity o η W t l ∘ Prod.fst := by
    funext q;dsimp [severity];rw [hW t ht];rfl
  have h := transfer_in_horizon ext p o hη hj hjv (show s+v≤n+r by dsimp [r];omega)
  rw [hsev _ _ hn,hsev _ _ (show s≤n by omega),hF s (by omega)] at h
  exact Padding.cond_le_of_product (ν:=ν) (run.filtration.le s) (severity_integrable run p o hη hn hj) h

/-- The drift/entry cancellation on a supplied finite run. In the public
interval theorem below it is applied to the compact normalized run, with
its virtual horizon already present. -/
theorem spectral_fixed_core (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hd : 0<d)
    {s h l : ℕ} (hh : 0<h) (hl : 0<l) (hn : s+h≤n) :
    ∀ᵐ w ∂P,P[value o η W (s+h) l|run.filtration s] w-value o η W s (h+l) w≤
      η*cutConstant*profile d (log (((h+l:ℕ):ℝ)/l)) :=
  fixed_from_transfer run p o hη hd (fun _ _ _ ↦ transfer_original run p o hη) hh hl hn

theorem gap_conditional (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) {s h l : ℕ} (hl : 0<l) (hn : s+h≤n) :
    ∀ᵐ w ∂P,P[Ball.gapAt o η (fun t u ↦ (W t u:Euc d)) s h l|run.filtration s] w =
      P[value o η W (s+h) l|run.filtration s] w-value o η W s (h+l) w := by
  have hi := value_integrable run p o hη hn hl
  have hj := value_integrable run p o hη (show s≤n by omega) (show 0<h+l by omega)
  have hm : Measurable[run.filtration s] (value o η W s (h+l)) := by
    have hp : 0<η*(h+l:ℕ) := by positivity
    change Measurable[run.filtration s] (fun w ↦ envelopeAt o (W s w) (η*(h+l:ℕ)))
    simp only [envelopeAt,dite_eq_left hp]
    exact (feasible_moreau_measurable p o hp).comp (run.adapted s (by omega))
  have e : Ball.gapAt o η (fun t u ↦ (W t u:Euc d)) s h l =
      value o η W (s+h) l - value o η W s (h+l) := by
    funext w
    simp only [Ball.gapAt,value,Pi.sub_apply,Nat.cast_add]
  rw [e]
  have hself := condExp_of_stronglyMeasurable (run.filtration.le s) hm.stronglyMeasurable hj
  filter_upwards [condExp_sub hi hj (run.filtration s)] with w h₁
  rw [h₁,Pi.sub_apply,hself]

/-! The actual public interval bound now follows the paper's reduction:
append the independent block, restart in a genuine compact ball, normalize
the compact window, apply the cancellation there, and restore the conditional
gap in the original experiment. The deterministic original initialization
allows a radius covering the entire padded prefix almost surely; completing
the prefix does not reveal any future observation. -/
set_option maxHeartbeats 800000 in
theorem spectral_fixed (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hd : 0<d)
    {s h l : ℕ} (hh : 0<h) (hl : 0<l) (hn : s+h≤n) :
    ∀ᵐ w ∂P,P[value o η W (s+h) l|run.filtration s] w-value o η W s (h+l) w≤
      η*cutConstant*profile d (log (((h+l:ℕ):ℝ)/l)) := by
  let r := s+(h+l)-n
  let ν := Padding.extraLaw μ r
  let R := ‖(x₀:Euc d)‖+(n+r)*η
  let K := Ball.domain H R η (h+l)
  have hr : ‖(x₀:Euc d)‖≤R := le_add_of_nonneg_right (by positivity)
  have hk : K.Nonempty := by
    refine ⟨x₀,x₀.2,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hr.trans (le_add_of_nonneg_right (by positivity : 0≤2*((h+l:ℕ):ℝ)*η))
  obtain ⟨seed',W',z',ext,_,_,_,_,⟨C⟩⟩ := Ball.ball_reduction run p o hη hl hn R hk
  have hn' : s+(h+l)≤n+r := by dsimp [r];omega
  have hcap : ∀ᵐ w ∂P.prod ν,∀ t≤s+(h+l),‖(W' t w:Euc d)‖≤R := by
    filter_upwards [Ball.state_radius ext hη (s:=0) (k:=n+r) (by omega),ext.initial] with w hw hi
    intro t ht
    have ht' := hw t (ht.trans hn')
    simp only [Nat.zero_add,hi] at ht'
    have hm := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (ht.trans hn') : (t:ℝ)≤(n+r:ℕ)) hη.le
    push_cast at hm
    dsimp [R]
    exact ht'.trans (add_le_add (le_refl _) hm)
  obtain ⟨x,X,rr,hX,hF⟩ := Ball.complete_window ext C hη hn' hr hcap
  let D := scaleDomain C.a K
  let q : ProxObjective D (populationRisk μ (Ball.lossUnits C.a loss)) :=
    Ball.risk_units C.a loss μ ▸ scaleObjective C.q C.pos
  have hbound := spectral_fixed_core rr C.population q (div_pos hη C.pos) hd
    (s:=s) (h:=h) (l:=l) hh hl (by omega)
  have hcond := gap_conditional rr C.population q (div_pos hη C.pos) hl
    (show s+h≤s+(h+l) by omega)
  have e : Ball.gapAt q (η/C.a) (fun t u ↦ (X t u:Euc d)) s h l =
      Ball.gapAt (scaleObjective C.q C.pos) (η/C.a) (fun t u ↦ C.a⁻¹ • (C.Y t u:Euc d)) 0 h l := by
    funext w
    simp only [Ball.gapAt,Nat.zero_add,hX h w]
    rw [show (X s w:Euc d)=C.a⁻¹ • (C.Y 0 w:Euc d) from by simpa only [Nat.add_zero] using hX 0 w]
    rw [Ball.envelope_congr (Ball.risk_units C.a loss μ) q (scaleObjective C.q C.pos),
        Ball.envelope_congr (Ball.risk_units C.a loss μ) q (scaleObjective C.q C.pos)]
  have hnorm : ∀ᵐ w ∂P.prod ν,
      (P.prod ν)[Ball.gapAt (scaleObjective C.q C.pos) (η/C.a)
        (fun t u ↦ C.a⁻¹ • (C.Y t u:Euc d)) 0 h l|ext.filtration s] w≤
        (η/C.a)*cutConstant*profile d (log (((h+l:ℕ):ℝ)/l)) := by
    have he : rr.filtration s=ext.filtration s := hF s (by omega)
    rw [e,he] at hcond
    rw [he] at hbound
    filter_upwards [hbound,hcond] with w hb hc
    exact hc.le.trans hb
  let f := Ball.gapAt o η (fun t u ↦ (W t u:Euc d)) s h l
  let B := η*cutConstant*profile d (log (((h+l:ℕ):ℝ)/l))
  have hpull : ∀ᵐ w ∂P.prod ν,(P[f|run.filtration s] ∘ Prod.fst) w≤B := by
    filter_upwards [hnorm,C.conditional,hcap] with w hnb hce hrad
    have hA : w∈Ball.event W' s R := hrad s (by omega)
    have hgapbound := (hce hA).symm.le.trans hnb
    have hpos := inv_pos.mpr C.pos
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      C.a⁻¹ * (P[f|run.filtration s] ∘ Prod.fst) w ≤
          (η/C.a)*cutConstant*profile d (log (((h+l:ℕ):ℝ)/l)) := hgapbound
      _ = C.a⁻¹ * B := by dsimp [B];ring
  have horig : ∀ᵐ w ∂P,P[f|run.filtration s] w≤B :=
    (Panel.fst_ae_iff ν).mp hpull
  filter_upwards [horig,gap_conditional run p o hη hl hn] with w hb he
  exact he.symm.le.trans hb
end LastIterate.Spectral
