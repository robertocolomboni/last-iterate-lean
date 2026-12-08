module
public import LastIterate.Refined.ChargePath
public import LastIterate.Refined.Partition
public import LastIterate.Tracking.Stopped

/-! One family of exceptional events at the actual refined openings,
and the deterministic charging conclusion on the complement of that
same family. The selected events satisfy the conditional bound in the
actual stopped sigma-field. -/
public section
namespace LastIterate.Manuscript
open Set Filter MeasureTheory ProbabilityTheory Real Signs Panel Panel.Commit Cross Refinement Refined
universe u v

/-- Paste the conditional exception bound for a countable selection
of measurable events. This is the same stopped-cell identity used
throughout the manuscript, now stated for the selected exception. -/
theorem selected_exception_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (G : Filtration ℕ mΩ) {σ : Ω → ℕ}
    (hσ : IsStoppingTime G (fun w ↦ (σ w:WithTop ℕ)))
    (B : ℕ → Set Ω) (hm : ∀ s,MeasurableSet (B s)) {ε : ℝ}
    (hsmall : ∀ s,CondSmall P (G s) (B s) ε) :
    CondSmall P hσ.measurableSpace {w | w∈B (σ w)} ε := by
  have he := condExp_selected_window_indicator (P:=P) G
    (σ:=σ) (K:=fun _ ↦ 0) hσ measurable_const (fun s _ ↦ B s)
    (fun _ _ ↦ True) (fun _ ↦ trivial) (fun s _ _ ↦ hm s)
  unfold CondSmall at hsmall ⊢
  filter_upwards [he,ae_all_iff.mpr hsmall] with w hw hh
  rw [hw]
  exact hh (σ w)

/-- The selected exception counts only actually opened history cells;
dates with no opening, or beyond the deterministic cutoff, contribute
the empty event. -/
theorem selected_open_exception {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (G : Filtration ℕ mΩ) {σ : Ω → ℕ}
    (hσ : IsStoppingTime G (fun w ↦ (σ w:WithTop ℕ))) (c : ℕ)
    (I : ℕ → Set Ω) (hI : ∀ s,MeasurableSet[G s] (I s))
    (hdate : ∀ s w,w∈I s → σ w=s)
    (Bad : Fin (c+1) → Set Ω) (hBad : ∀ s,MeasurableSet (Bad s)) {ε : ℝ} (hε : 0≤ε)
    (hsmall : ∀ s,CondSmall P (G s.val) (Bad s) ε) :
    CondSmall P hσ.measurableSpace {w | ∃ s : Fin (c+1),w∈I s.val ∧ w∈Bad s} ε := by
  let B (s : ℕ) : Set Ω := if hs : s≤c then I s∩Bad ⟨s,by omega⟩ else ∅
  have hm s : MeasurableSet (B s) := by
    dsimp only [B];split_ifs with hs
    · exact ((G.le s) _ (hI s)).inter (hBad ⟨s,by omega⟩)
    · exact MeasurableSet.empty
  have hb s : CondSmall P (G s) (B s) ε := by
    by_cases hs : s≤c
    · have hsub : B s⊆Bad ⟨s,by omega⟩ := by
        simp only [B,dite_eq_left hs]
        exact inter_subset_right
      exact CondSmall.of_subset (hm s) (hBad ⟨s,by omega⟩) hsub (hsmall ⟨s,by omega⟩)
    · simp only [B,dite_eq_right hs,CondSmall,indicator_empty]
      change P[(0:Ω → ℝ) | G s]≤ᵐ[P] fun _ ↦ ε
      rw [condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ hε
  have hsel := selected_exception_bound G hσ B hm hb
  have heq : {w | w∈B (σ w)}={w | ∃ s : Fin (c+1),w∈I s.val ∧ w∈Bad s} := by
    ext w
    change w∈B (σ w) ↔ ∃ s : Fin (c+1),w∈I s.val ∧ w∈Bad s
    constructor
    · intro hw
      by_cases hs : σ w≤c
      · exact ⟨⟨σ w,by omega⟩,by simpa only [B,dite_eq_left hs,mem_inter_iff] using hw⟩
      · simp only [B,dite_eq_right hs,mem_empty_iff_false] at hw
    · rintro ⟨s,hi,hb⟩
      have hs : s.val≤c := by omega
      rw [hdate _ _ hi]
      simpa only [B,dite_eq_left hs,Fin.eta] using
        (show w∈I s.val∩Bad s from ⟨hi,hb⟩)
  exact heq ▸ hsel

variable {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {d n r Q : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

set_option maxHeartbeats 1000000 in
/-- Aux. many level crossings force envelope growth. The scalar room
and local-panel premises are precisely the already proved configured
inputs of the manuscript's refined comparison procedure, not new
assumptions on a learner. Every conditional exception and the final
implication use the same selector, product law, records, and energy. -/
theorem aux_expect_charge (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (hη : 0<η) (hH : Convex ℝ H) (hc : IsClosed H)
    (hdiam : ∀ x∈H,∀ y∈H,‖x-y‖≤2) (hd : 0<d) (hn : 0<n)
    {c₀ C γ L h z u α : ℝ} (hpanel : FixedPanelUniform.{u,v} 4380000 c₀ C γ Q)
    (hC : 0≤C) (hγ : γ≤1) (hQ : 0<Q) (hL : 1≤L) (he : h=L/((20*d:ℕ)+1))
    (hα : 0<α) (hα' : α≤1/8) (hu : 2≤u) (hzmin : 10^12*(1+sqrt d)≤z)
    (hzL : z≤L) (htall : 10^15*(1+(2/(η*sqrt n))^2)≤L)
    (hr : C*((d:ℝ)+(20*d:ℕ)+2)≤(r+1:ℕ))
    (hcost : exp 1*10^12*(1+log 4+6*log (1+L)+u+sqrt u*z)≤α*h/12)
    (hsmall : 2*(4*(8*(exp 1*4380000)))^2*u≤α*h/12)
    (hsize : 8*(4*(exp 1*4380000)*sqrt u)^2≤h)
    (hangle : 2/L+16*(4*(exp 1*4380000)*sqrt u)^2/h≤1/(4*sqrt d))
    (hgeom : 1≤4*(exp 1*4380000)*sqrt u)
    (hsep : 2+h/8≤L/2) (hvar : 2+α*h+h/8≤h/2) (hcap : C*(α*h+u)/γ≤h/8)
    (hprior : 2+h/8+α*h+C*u≤h) (hk : cutoff n Q (r+1) L<n) :
    let o := p.proxObjective (by norm_num) hH hc
    let m := 20*d
    let c := n-cutoff n Q (r+1) L
    let P' := P.prod (bankLaw Q m n (r+1))
    let W' (a : ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let R (i : ℕ) := actual_stage_run run hQ m (r+1) i
    let τ := ordinaryTimes o hη W' n m c L h
    let I (i : Fin m) (s : ℕ) := levelOpen o hη W' n Q (r+1) c L h z i s
    let ε := refineFailure Q (r+1) u c₀ C
    let J := activeRecords (R 0) p o hη m hQ hL hk h z
    ∃ g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d,
      (∀ j,Measurable (g j)) ∧
      ∃ hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a),
      ∃ Bad : Fin m → Fin (c+1) → Set (Ω × Bank m n (r+1)),
        (∀ i s,MeasurableSet (Bad i s) ∧ CondSmall P' ((R i.val).filtration s.val) (Bad i s) ε ∧
          ∀ᵐ w ∂P',w∈I i s.val → w∉Bad i s →
            cellGood g o hη x₀ W hH hg n Q c L h z (α*h) u C γ i s.val w) ∧
        let Selected (i : Fin m) : Set (Ω × Bank m n (r+1)) :=
          {w | ∃ s : Fin (c+1),w∈I i s.val ∧ w∈Bad i s}
        (∀ i : Fin m,∃ hτ : IsStoppingTime (R i.val).filtration (fun w ↦ (τ i w:WithTop ℕ)),
          CondSmall P' hτ.measurableSpace (Selected i) ε) ∧
        (∀ᵐ w ∂P',
          (∀ i,τ i w≤c ∧ w∈stageOK o hη W' n c z 0 (τ i w)) →
          (∀ i,w∉Selected i) →
          4*L<forecastValue o hη W' n n w →
          α*L/10≤J.energy (terminalEnvelope o hη W' n) w ∧
          (α/10)*η*L≤η*J.energy (terminalEnvelope o hη W' n) w) := by
  intro o m c P' W' R τ I ε J
  let : IsProbabilityMeasure (bankLaw Q m n (r+1)) := bankLaw_probability _ _ _ hQ
  let : IsProbabilityMeasure P' := by dsimp [P'];infer_instance
  have hbound : Bornology.IsBounded H := Metric.isBounded_iff.mpr ⟨2,by
    intro x hx y hy;simpa only [dist_eq_norm] using hdiam x hx y hy⟩
  have hz : 0≤z := (mul_nonneg (by norm_num) (by positivity)).trans hzmin
  have hh : 0<h := he ▸ (by positivity)
  obtain ⟨g,hgm,hg⟩ := commitment_maps o r
  have hcell (i : Fin m) (s : Fin (c+1)) :
      ∃ B : Set (Ω × Bank m n (r+1)),MeasurableSet B ∧
        CondSmall P' ((R i.val).filtration s.val) B ε ∧
        ∀ᵐ w ∂P',w∈I i s.val → w∉B →
          cellGood g o hη x₀ W hH hg n Q c L h z (α*h) u C γ i s.val w :=
    cell_success run p o hη hH hc hbound g hgm hg hpanel hQ hL hz hzL hu
      (mul_nonneg hα.le hh.le) hk i s.val (by omega) hr hcost hsmall
  choose Bad hBad hsmallB hgood using hcell
  refine ⟨g,hgm,hg,Bad,fun i s ↦ ⟨hBad i s,hsmallB i s,hgood i s⟩,?_⟩
  intro Selected
  have hε : 0≤ε := by
    dsimp only [ε];unfold refineFailure
    have hsp : 1≤span Q (r+1) := Nat.mul_pos (by decide) (pow_pos hQ _)
    have := log_nonneg (show (1:ℝ)≤span Q (r+1) from Nat.one_le_cast.mpr hsp)
    positivity
  refine ⟨?_,?_⟩
  · intro i
    have hτ : IsStoppingTime (R i.val).filtration (fun w ↦ (τ i w:WithTop ℕ)) :=
      (R i.val).first_forecast_crossing_stopping p o hη (Nat.sub_le ..) _
    exact ⟨hτ,selected_open_exception (P:=P') (R i.val).filtration hτ c (I i)
      (fun s ↦ levelOpen_adapted (R i.val) p o hη (Nat.sub_le ..) Q (r+1) L h z i s)
      (fun _ _ hw ↦ hw.1) (Bad i) (hBad i) hε (hsmallB i)⟩
  · let V := forecastValue o hη W' n
    let lev (i : Fin m) := 2*L+(i.val+1:ℝ)*h
    have hinit w (i : Fin m) : V 0 w<lev i := by
      have ht := forecast_initial_cap o hη W' hn hdiam w
      change V 0 w≤_ at ht
      have hnon : 0≤(i.val+1:ℝ)*h := by positivity
      dsimp [lev];nlinarith only [ht,htall,sq_nonneg (2/(η*sqrt n)),hnon]
    filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hgood i)),(R 0).forecast_jump p o hη,
      bank_support P (m:=m) (n:=n) (r:=r+1) hQ] with w hw hj hrow
    intro hhit hnone hhigh
    have hterm : optimalRisk H μ loss+η*(4*L)<populationRisk μ loss (W n w.1) := by
      change 4*L<forecastValue o hη W n n w.1 at hhigh
      rw [forecastValue,Nat.sub_self,ProxObjective.orbit_zero] at hhigh
      rw [lt_div_iff₀ hη] at hhigh
      unfold excessRisk at hhigh
      linarith only [hhigh]
    have henergy : α*L/10≤J.energy (terminalEnvelope o hη W' n) w := by
      apply charge_path run p o hη hH g hg hd hQ hL hk he hα hα' w hhit
        (fun i ↦ firstCross_visit (V:=V) (hinit w i) (fun s hs ↦ hj s (hs.trans_le (Nat.sub_le ..))) (hhit i).1)
        _ _ hgeom hsize hangle hsep hvar hcap hγ hprior hterm
      · intro i s hs hi
        let a : Fin (c+1) := ⟨s,by omega⟩
        exact hw i a hi (fun hb ↦ hnone i ⟨a,hi,hb⟩)
      · intro i s hs b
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
    refine ⟨henergy,?_⟩
    convert mul_le_mul_of_nonneg_left henergy hη.le using 1
    ring

end LastIterate.Manuscript
