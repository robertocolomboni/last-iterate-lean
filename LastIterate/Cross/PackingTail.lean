module

public import LastIterate.Cross.PackingPath
public import LastIterate.Cross.ProtocolControl
public import LastIterate.Cross.CutFailure

/-! Same nonasymptotic stopped experiment, now with the distinct dimension parameter p=3^d at every numerical choice and in the six-level multiplier. -/

public section
namespace LastIterate.PackingAlternative
open LastIterate.Cross
open Set Filter Real MeasureTheory ProbabilityTheory Signs Panel Panel.Commit Module
universe u v
variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {d n r Q : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem configured_tail (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hH : Convex ℝ H) (hc : IsClosed H)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (hn : 0<n)
    {c₀ C γ L h z u v : ℝ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hC : 0≤C) (hγ : γ≤1) (hQ : 0<Q) (hL : 1≤L) (hh : 0<h) (hv : 0≤v) (hu : 2≤u)
    (hzL : z≤L) (hzmin : 10^12*(1+sqrt (3^d:ℕ))≤z)
    (htall : 10^15*(1+(2/(η*sqrt n))^2)≤L)
    (hcut : 1600000000000000*(1+log (cutoff n Q (r+1) L)+2*u+(2/(η*sqrt n))^2)≤L)
    (hheight : (6*3^d:ℕ)*h≤L) (hr : C*(((3^d:ℕ):ℝ)+(6*3^d:ℕ)+2)≤(r+1:ℕ))
    (hcost : ∀ s≤n-cutoff n Q (r+1) L, cutoff n Q (r+1) L<n →
      exp 1*(1000000000000*forecastCost (n-s) (stageT n Q (r+1) L s) u z)≤v)
    (hsize : 8*(4*(exp 1*4380000)*sqrt u)^2≤h)
    (hangle : 2/L+16*(4*(exp 1*4380000)*sqrt u)^2/h≤1/(4*sqrt (3^d:ℕ)))
    (hB : 1≤4*(exp 1*4380000)*sqrt u)
    (hsep : 2+h/8≤L/2) (hvar : 2+v+h/8≤h/2)
    (hcap : C*(v+u)/γ≤h/8) (hprior : 2+h/8+v+C*u≤h) :
    let m : ℕ := 6*3^d
    let ε := (C*((r+1:ℕ)+1)*exp (-u)+C*exp (-c₀*(r+1:ℕ)))+exp (-u)+exp (-u)
    P.real {w | 4*L<excessRisk H μ loss (W n w)/η} ≤
      exp (-u)+(exp (-L/10^12)+m*(4*exp (-(z^2/10^13))))+m*ε := by
  intro m ε
  have hdp : d ≤ 3^d := Nat.lt_pow_self (by decide) |>.le
  have hr' : C*((d:ℝ)+m+2)≤(r+1:ℕ) := le_trans (mul_le_mul_of_nonneg_left (by gcongr) hC) hr
  have hz' : 10^12*(1+sqrt d)≤z := le_trans (by gcongr) hzmin
  have hhalf : 1/(4*sqrt (3^d:ℕ))≤(1/2:ℝ) := by
    have ha : 1≤sqrt (3^d:ℕ) := (Real.one_le_sqrt).2 (by exact_mod_cast Nat.one_le_pow d 3 (by decide))
    rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith
  let k := cutoff n Q (r+1) L
  let c := n-k
  let o := p.proxObjective (by norm_num) hH hc
  let P' := P.prod (bankLaw Q m n (r+1))
  let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
  let R := actual_stage_run run hQ m (r+1) 0
  let : IsProbabilityMeasure (bankLaw Q m n (r+1)) := bankLaw_probability _ _ _ hQ
  let V := forecastValue o hη W' n
  let E := {w | 4*L<V n w}
  let Cut := {w | L/2<max (V n w-V c w) 0}
  let lev (i : Fin m) := 2*L+(i.val+1)*h
  let τ := fun i : Fin m ↦ firstCross V c (lev i)
  let early := {w | ∃ i,τ i w≤c ∧ (τ i w≤n-outerCutoff n (2/(η*sqrt n)) ∨
    z<midpointSlope o hη (n-τ i w) (W' (τ i w) w))}
  obtain ⟨hk₀,hkn,_⟩ := cutoff_bounds (Q := Q) (r := r+1) hn hQ (by linarith : 0≤L)
  change 0<k at hk₀
  change k≤n at hkn
  have hpp : P'.real E=P.real {w | 4*L<excessRisk H μ loss (W n w)/η} := by
    have hV : Measurable (forecastValue o hη W n n) := (run.forecastValue_adapted p o hη le_rfl n).mono (run.filtration.le _) le_rfl
    have heq : forecastValue o hη W n n=(fun w ↦ excessRisk H μ loss (W n w)/η) := by
      funext w;simp only [forecastValue,Nat.sub_self,ProxObjective.orbit_zero]
    rw [heq] at hV
    have he : E=Prod.fst ⁻¹' {w | 4*L<excessRisk H μ loss (W n w)/η} := by
      ext w;change (4*L<forecastValue o hη W n n w.1) ↔ _;rw [heq];rfl
    rw [he]
    exact measurePreserving_fst.measureReal_preimage (measurableSet_lt measurable_const hV).nullMeasurableSet
  rw [← hpp]
  have hearly₀ : 0≤exp (-L/10^12)+m*(4*exp (-(z^2/10^13))) := by positivity
  have hε : 0≤ε := by dsimp [ε];positivity
  have hcut₀ : P'.real Cut≤exp (-u) := R.cut_failure p hH hc hη hdiam hk₀ hkn hu (by linarith) hcut
  have hinit (w) (i : Fin m) : V 0 w<lev i := by
    have hi := forecast_initial_cap o hη W' hn hdiam w
    change V 0 w≤_ at hi
    dsimp [lev]
    have hpos : 0≤((i.val:ℝ)+1)*h := by positivity
    nlinarith only [hi,htall,sq_nonneg (2/(η*sqrt n)),hpos]
  have vl (i : Fin m) : lev i≤3*L := by
    have hi : (i.val:ℝ)+1≤(6*3^d:ℕ) := by exact_mod_cast i.2
    dsimp only [lev]
    linarith only [hheight,mul_le_mul_of_nonneg_right hi hh.le]
  by_cases hk : k<n
  · have hcn : c<n := by dsimp [c];omega
    have hst : P'.real early≤exp (-L/10^12)+m*(4*exp (-(z^2/10^13))) := by
      have hlev (i : Fin m) : 2*L≤lev i := le_add_of_nonneg_right (by positivity)
      exact R.bad_first_crossings p hH hc hη hdiam hcn lev hlev htall (by simpa using hz')
    have hbound : Bornology.IsBounded H := Metric.isBounded_iff.mpr ⟨2,by
      intro x hx y hy;simpa only [dist_eq_norm] using hdiam x hx y hy⟩
    obtain ⟨g,hgm,hg⟩ := commitment_maps o r
    obtain ⟨D,_,hpd,hgood⟩ := stage_partition run p o hη hH hc hbound g hgm hg hpanel hC hQ hL
      (show 0≤z by have := sqrt_nonneg d;linarith only [this,hz']) hzL hu hk hr' (fun s hs ↦ hcost s hs hk)
    have hsub : E≤ᵐ[P'] Cut∪early∪D := by
      filter_upwards [hgood,R.forecast_jump p o hη,bank_support P (m := m) (n := n) (r := r+1) hQ] with w hgω hj hrow
      intro hE
      by_contra hout
      have hcutw : max (V n w-V c w) 0≤L/2 := not_lt.mp (fun h ↦ hout (.inl (.inl h)))
      have hhits := all_first_crossed_of_small_terminal lev (by linarith : 0≤L) vl (show 4*L<V n w from hE) hcutw
      have hhit (i : Fin m) : τ i w≤c ∧ w∈stageOK o hη W' n c z i.val (τ i w) := by
        have hh' := hhits i
        change τ i w≤c at hh'
        have he : ¬ (τ i w≤n-outerCutoff n (2/(η*sqrt n)) ∨ z<midpointSlope o hη (n-τ i w) (W' (τ i w) w)) :=
          fun he ↦ hout (.inl (.inr ⟨i,hh',he⟩))
        rw [not_or] at he
        exact ⟨hh',by simpa only [stageOK,ite_eq_left (And.intro hh' (lt_of_not_ge he.1)),mem_ofPred_eq] using le_of_not_gt he.2⟩
      exact PackingAlternative.successful_path p o hη hH g hg hQ hL hk hh hv hγ hsize (hangle.trans hhalf) hB hsep hvar hcap hprior hheight
        w hhit (hinit w) (fun s hs ↦ hj s (hs.trans hcn)) (fun i b ↦ (hrow i b).1) (hgω (fun h ↦ hout (.inr h))) hE
    exact (ENNReal.toReal_mono (measure_ne_top P' _) (measure_mono_ae hsub)).trans
      ((measureReal_union_le (μ := P') (Cut∪early) D).trans
        (add_le_add ((measureReal_union_le Cut early).trans (add_le_add hcut₀ hst)) hpd))
  · have hc₀ : c=0 := by dsimp only [c];omega
    have hsub : E⊆Cut := by
      intro w hw
      by_contra hout
      have hsmall : max (V n w-V c w) 0≤L/2 := le_of_not_gt hout
      have hhits := all_first_crossed_of_small_terminal lev (by linarith : 0≤L) vl (show 4*L<V n w from hw) hsmall
      let i : Fin m := ⟨0,by dsimp only [m];positivity⟩
      have hi : lev i≤V (τ i w) w := ((firstCross_spec V c (lev i) w).resolve_left
        (fun he ↦ (not_lt_of_ge (show firstCross V c (lev i) w≤c from hhits i)) (he.symm ▸ Nat.lt_succ_self c))).2
      have he : τ i w=0 := by have ha : τ i w≤c := hhits i;omega
      rw [he] at hi
      exact (hinit w i).not_ge hi
    exact (measureReal_mono hsub).trans (hcut₀.trans (by linarith only [hearly₀,mul_nonneg (Nat.cast_nonneg m) hε]))

end LastIterate.PackingAlternative
