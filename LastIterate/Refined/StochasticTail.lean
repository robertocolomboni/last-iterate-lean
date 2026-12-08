module
public import LastIterate.Refined.ChargePath
public import LastIterate.Refined.Partition
public import LastIterate.Refined.CutTail

/-! One refined tail step on the original probability space. Weighted
panel failures and the energy tail are charged to the first opening,
not to a terminal acceptance. -/
public section
namespace LastIterate.Refined
open Set Filter Real MeasureTheory ProbabilityTheory Signs Panel Panel.Commit Cross Refinement LastIterate.Localization
universe u v
variable {Ω : Type v} {Z : Type u} [MeasurableSpace Ω] [MeasurableSpace Z] {d n r Q : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem stochastic_tail (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hH : Convex ℝ H) (hc : IsClosed H)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (hd : 0<d) (hn : 0<n)
    {c₀ C γ L h z u α B : ℝ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hC : 0≤C) (hγ : γ≤1) (hQ : 0<Q) (hL : 1≤L) (he : h=L/((20*d:ℕ)+1))
    (hα : 0<α) (hα' : α≤1/8) (hB : 0≤B) (hu : 2≤u) (hzmin : 10^12*(1+sqrt d)≤z)
    (hzL : 16*z≤L) (htall : 10^15*(1+(2/(η*sqrt n))^2)≤L)
    (hr : C*((d:ℝ)+(20*d:ℕ)+2)≤(r+1:ℕ)) (hspan : log (span Q (r+1))≤B*d)
    (hcost : exp 1*10^12*(1+log 4+6*log (1+L)+u+sqrt u*z)≤α*h/12)
    (hsmall : 2*(4*(8*(exp 1*4380000)))^2*u≤α*h/12)
    (hsize : 8*(4*(exp 1*4380000)*sqrt u)^2≤h)
    (hangle : 2/L+16*(4*(exp 1*4380000)*sqrt u)^2/h≤1/(4*sqrt d))
    (hgeom : 1≤4*(exp 1*4380000)*sqrt u)
    (hsep : 2+h/8≤L/2) (hvar : 2+α*h+h/8≤h/2) (hcap : C*(α*h+u)/γ≤h/8)
    (hprior : 2+h/8+α*h+C*u≤h)
    (hpartbudget : (20*d:ℕ)*refineFailure Q (r+1) u c₀ C≤1/10000)
    (henergybudget : radiusEnergy B*dimPenalty d/(α*L/10)≤1/100) :
    P.real {w | 4*L<excessRisk H μ loss (W n w)/η} ≤ P.real {w | L≤excessRisk H μ loss (W n w)/η}/16+
      (exp (-L/10^12)+(20*d:ℕ)*(4*exp (-(z^2/10^13)))+
        (10^18*(1+B)*(1+d+log (1+L)+2/(η*sqrt n))/L)^2) := by
  let m := 20*d
  let k := cutoff n Q (r+1) L
  let c := n-k
  let o := p.proxObjective zero_le_one hH hc
  let P' := P.prod (bankLaw Q m n (r+1))
  let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
  let R := actual_stage_run run hQ m (r+1) 0
  let : IsProbabilityMeasure (bankLaw Q m n (r+1)) := bankLaw_probability _ _ _ hQ
  let V := forecastValue o hη W' n
  let F := {w | 4*L<V n w}
  let B₁ := {w | L≤V n w}
  let Cut := {w | L/2<max (V n w-V c w) 0}
  let lev (i : Fin m) := 2*L+(i.val+1)*h
  let τ := ordinaryTimes o hη W' n m c L h
  let early := {w | ∃ i,τ i w≤c ∧ (τ i w≤n-outerCutoff n (2/(η*sqrt n)) ∨
    z<midpointSlope o hη (n-τ i w) (W' (τ i w) w))}
  have ht₀ : 0<L := by linarith
  have hh : 0<h := he ▸ (by positivity)
  have hz : 0≤z := by linarith only [sqrt_nonneg d,hzmin]
  have hz' : z≤L := by linarith
  have hm : 0<m := by dsimp [m];omega
  obtain ⟨hk₀,hkn,_⟩ := cutoff_bounds (Q := Q) (r := r+1) hn hQ ht₀.le
  change 0<k at hk₀
  change k≤n at hkn
  have hV : Measurable (forecastValue o hη W n n) := (run.forecastValue_adapted p o hη le_rfl n).mono (run.filtration.le _) le_rfl
  have heq : forecastValue o hη W n n=(fun w ↦ excessRisk H μ loss (W n w)/η) := by
    funext w;simp only [forecastValue,Nat.sub_self,ProxObjective.orbit_zero]
  rw [heq] at hV
  have hF : P'.real F=P.real {w | 4*L<excessRisk H μ loss (W n w)/η} := by
    have he' : F=Prod.fst ⁻¹' {w | 4*L<excessRisk H μ loss (W n w)/η} := by
      ext w;change (4*L<forecastValue o hη W n n w.1) ↔ _;rw [heq];rfl
    rw [he'];exact measurePreserving_fst.measureReal_preimage (measurableSet_lt measurable_const hV).nullMeasurableSet
  have hB₁ : P'.real B₁=P.real {w | L≤excessRisk H μ loss (W n w)/η} := by
    have he' : B₁=Prod.fst ⁻¹' {w | L≤excessRisk H μ loss (W n w)/η} := by
      ext w;change (L≤forecastValue o hη W n n w.1) ↔ _;rw [heq];rfl
    rw [he'];exact measurePreserving_fst.measureReal_preimage (measurableSet_le measurable_const hV).nullMeasurableSet
  rw [← hF,← hB₁]
  have hcut := cut_tail R p hH hc hη hdiam hn hQ ht₀ hB hspan
  change P'.real Cut≤_ at hcut
  have hi₀ w : V 0 w<L := by
    have hi := forecast_initial_cap o hη W' hn hdiam w
    change V 0 w≤_ at hi
    nlinarith only [hi,htall,sq_nonneg (2/(η*sqrt n))]
  have hinit w (i : Fin m) : V 0 w<lev i := (hi₀ w).trans_le (by dsimp [lev];linarith only [ht₀,show 0≤((i.val:ℝ)+1)*h by positivity])
  have vl (i : Fin m) : lev i≤3*L := by
    have hi : (i.val:ℝ)+1≤(m:ℝ)+1 := by exact_mod_cast (Nat.succ_le_succ i.2.le)
    have hmul : ((m:ℝ)+1)*h=L := by dsimp only [m];rw [he];field_simp
    dsimp only [lev];linarith only [mul_le_mul_of_nonneg_right hi hh.le,hmul]
  by_cases hk : k<n
  · have hcn : c<n := by dsimp [c];omega
    have hst : P'.real early≤exp (-L/10^12)+m*(4*exp (-(z^2/10^13))) := by
      have hlev (i : Fin m) : 2*L≤lev i := le_add_of_nonneg_right (by positivity)
      exact R.bad_first_crossings p hH hc hη hdiam hcn lev hlev htall (by simpa using hzmin)
    have hbound : Bornology.IsBounded H := Metric.isBounded_iff.mpr ⟨2,by
      intro x hx y hy;simpa only [dist_eq_norm] using hdiam x hx y hy⟩
    obtain ⟨g,hgm,hg⟩ := commitment_maps o r
    obtain ⟨D,_,hpd,hgood⟩ := actual_partition run p o hη hH hc hbound g hgm hg hpanel hm hC hQ hL hh.le hz hz' hu
      (mul_nonneg hα.le hh.le) hk hr hcost hsmall
    let A := ⋃ j : Fin (c+1),firstCell τ ⟨0,hm⟩ (stageOK o hη W' n c z 0) j.val
    let energy := (activeRecords R p o hη m hQ hL hk h z).energy (terminalEnvelope o hη W' n)
    let Fail := {w | α*L/10≤energy w}
    obtain ⟨_,_,_,_,hA,hE⟩ := actual_energy R p o hη hd hQ hL hk hh.le hzL hz' hspan (show 0<α*L/10 by positivity)
    change P'.real A≤2*P'.real B₁ at hA
    change P'.real Fail≤_*P'.real A at hE
    change P'.real D≤_*P'.real A at hpd
    have hsub : F≤ᵐ[P'] Cut∪early∪D∪Fail := by
      filter_upwards [hgood,R.forecast_jump p o hη,bank_support P (m := m) (n := n) (r := r+1) hQ] with w hgω hj hrow
      intro hf
      by_contra hout
      have hcutw : max (V n w-V c w) 0≤L/2 := not_lt.mp (fun h ↦ hout (.inl (.inl (.inl h))))
      have hhits := all_first_crossed_of_small_terminal lev ht₀.le vl (show 4*L<V n w from hf) hcutw
      have hhit (i : Fin m) : τ i w≤c ∧ w∈stageOK o hη W' n c z 0 (τ i w) := by
        have hh' : τ i w≤c := hhits i
        have he' : ¬ (τ i w≤n-outerCutoff n (2/(η*sqrt n)) ∨ z<midpointSlope o hη (n-τ i w) (W' (τ i w) w)) :=
          fun ha ↦ hout (.inl (.inl (.inr ⟨i,hh',ha⟩)))
        rw [not_or] at he'
        exact ⟨hh',by simpa only [stageOK,ite_eq_left (And.intro hh' (lt_of_not_ge he'.1)),mem_ofPred_eq] using le_of_not_gt he'.2⟩
      have hterm : optimalRisk H μ loss+η*(4*L)<populationRisk μ loss (W n w.1) := by
        change 4*L<forecastValue o hη W n n w.1 at hf
        rw [heq] at hf
        change 4*L<excessRisk H μ loss (W n w.1)/η at hf
        rw [lt_div_iff₀ hη] at hf;unfold excessRisk at hf;linarith only [hf]
      apply hout ∘ Or.inr
      apply charge_path run p o hη hH g hg hd hQ hL hk he hα hα' w hhit
        (fun i ↦ firstCross_visit (V := V) (hinit w i) (fun s hs ↦ hj s (hs.trans hcn)) (hhit i).1)
        (hgω (fun h ↦ hout (.inl (.inr h)))) _ hgeom hsize hangle hsep hvar hcap hγ hprior hterm
      intro i s hs b
      let t := stopT n Q (r+1) L s
      obtain ⟨ht,hTJ,hJ,_⟩ := stop_room hQ hL hk hs
      change 0<t at ht
      have htn : t≤n := by omega
      let idx : BankIndex m n := (i,⟨t-1,by omega⟩)
      rw [stageK_actual i ht htn]
      apply le_trans _ (hrow idx b).1
      change t≤(t-1+1)*Q^b.val
      rw [Nat.sub_add_cancel ht]
      exact Nat.le_mul_of_pos_right _ (pow_pos hQ _)
    have hall := (ENNReal.toReal_mono (measure_ne_top P' _) (measure_mono_ae hsub)).trans
      ((measureReal_union_le (μ := P') (Cut∪early∪D) Fail).trans
        (add_le_add ((measureReal_union_le (Cut∪early) D).trans
          (add_le_add ((measureReal_union_le Cut early).trans (add_le_add hcut hst)) hpd)) hE))
    have hm₁ := mul_le_mul_of_nonneg_right hpartbudget (measureReal_nonneg (μ := P') (s := A))
    have hm₂ := mul_le_mul_of_nonneg_right henergybudget (measureReal_nonneg (μ := P') (s := A))
    change P'.real F≤_ at hall
    linarith only [hall,hm₁,hm₂,hA,measureReal_nonneg (μ := P') (s := B₁)]
  · have hc₀ : c=0 := by dsimp only [c];omega
    have hsub : F⊆Cut := by
      intro w hw
      change L/2<max (V n w-V c w) 0
      rw [hc₀]
      apply lt_of_lt_of_le _ (le_max_left ..)
      change 4*L<V n w at hw
      linarith only [hw,hi₀ w,ht₀]
    have hall := (measureReal_mono (μ := P') hsub).trans hcut
    linarith only [hall,measureReal_nonneg (μ := P') (s := B₁),exp_pos (-L/10^12),
      mul_nonneg (Nat.cast_nonneg (20*d)) (mul_nonneg (by norm_num : (0:ℝ)≤4) (exp_pos (-(z^2/10^13))).le)]

end LastIterate.Refined

