module
public import LastIterate.Spectral.OneTune
/-! The true single terminal-window grid estimate, on an arbitrary
opening-measurable event. It assumes precisely the local radius moments;
their production from dissipation is separate. -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement
open scoped BigOperators Classical
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem one_window_grid (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss)) (hd : 0<d) {s l k : ℕ}
    (hl : 0<l) (hlk : l≤k) (hs : s+k≤n) (E : Set Ω) (hE : MeasurableSet[run.filtration s] E)
    {T K L : ℝ} (hT : log ((k:ℝ)/l)≤T) (hw : 2≤T/d) (hK : 0≤K) (hL : 0≤L) :
    let o := scaleObjective o₀ hη
    let X := scaledPath η W
    let F w := envelopeAt o (X n w) l-envelopeAt o (X n w) k
    (∀ j,0<j → j≤k → ∀ᵐ w ∂P,w∈E → P[fun u ↦ (rowRadius o X n j u)^2 | run.filtration s] w≤K*j ∧
      P[fun u ↦ (rowRadius o X n j u)^4/(j:ℝ)^2 | run.filtration s] w≤L) →
    ∀ᵐ w ∂P,w∈E → P[F | run.filtration s] w≤24000*energyFactor 1 K L*(1+profile d T) := by
  intro o X F hrad
  let R := gridRatio (T/d)
  let cap := ⌊1+T/(2*log R)⌋₊
  let J := single hl hlk hs E hE
  have hR : 2≤R := le_max_left ..
  have bare : recordFiltration run.filtration (fun _ ↦ ⊥) (fun _ ↦ bot_le)=run.filtration := by
    apply Filtration.ext; funext s; change run.filtration s⊔(⨆ (j : ℕ) (_ : j≤s),(⊥ : MeasurableSpace Ω))=run.filtration s; simp
  have hind : Indep (run.filtration n) (⊥ : MeasurableSpace Ω) P := indep_bot_right _
  have h := multi_grid_energy_raw run p hη o₀ (fun _ ↦ ⊥) (fun _ ↦ bot_le) bot_le (fun _ ↦ bot_le) hind
  generalize he : recordFiltration run.filtration (fun _ ↦ ⊥) (fun _ ↦ bot_le)=G at h
  rw [he.symm.trans bare] at h
  have hdate (w) : (J.dates w).card≤1 := by rw [single_dates]; split_ifs <;> simp
  have hp t a b w := single_pick hl hlk hs E hE t a b w
  have hi t w a b (he : J.pick t w=some (a,b)) : s≤t := ((hp ..).mp he).1.ge
  have hc w t u (htu : t<u) a b a' b' (h₁ : J.pick t w=some (a,b)) (h₂ : J.pick u w=some (a',b')) : 2*b'≤a := by
    have h₃ := ((hp ..).mp h₁).1; have h₄ := ((hp ..).mp h₂).1; omega
  have hlocal t a b j (hj : 0<j) (hb : j≤b) : ∀ᵐ w ∂P,J.pick t w=some (a,b) →
      P[fun u ↦ (rowRadius o X n j u)^2 | run.filtration t] w≤K*j ∧
      P[fun u ↦ (rowRadius o X n j u)^4/(j:ℝ)^2 | run.filtration t] w≤L := by
    by_cases hcond : t=s ∧ l=a ∧ k=b
    · obtain ⟨rfl,rfl,rfl⟩ := hcond
      exact (hrad j hj hb).mono fun w hh hr ↦ hh (((hp ..).mp hr).2.1)
    · exact .of_forall fun w hh ↦ (hcond ⟨((hp ..).mp hh).1,((hp ..).mp hh).2.2⟩).elim
  let M := J.asMulti hc
  have hpre' := h M (fun _ ↦ s) (isStoppingTime_const run.filtration s)
    (fun t w a b hp ↦ hi t w a b ((J.singleton_mem t a b w).mp hp)) hR hd 1 cap
    (fun w ↦ by rw [show (∑ t∈range (n+1),(M.picks t w).card)=(J.dates w).card from J.asMulti_count hc w];exact hdate w)
    (fun w ↦ by rw [show (M.unionGrid R hR).live w=(J.grids R hR).live w from J.asMulti_live hc hR w]
                exact single_count hl hlk hs hR E hE w hT)
    K L hK hL (fun t a b j hj hb ↦ (hlocal t a b j hj hb).mono
      (fun w hw hp ↦ hw ((J.singleton_mem t a b w).mp hp)))
  have hpre := hpre'.1
  rw [show M.energy _=J.energy _ from J.asMulti_energy hc _] at hpre
  rw [IsStoppingTime.measurableSpace_const,show J.energy _=E.indicator F from single_energy ..] at hpre
  simp only [Nat.cast_id] at hpre
  have hx w : X n w∈scaleDomain η H := by simp [X,scaledPath,scaleDomain,smul_smul,hη.ne']
  have hm : Measurable (X n) := ((measurable_subtype_coe.comp ((run.adapted n le_rfl).mono (run.filtration.le n) le_rfl)).const_smul η⁻¹)
  have hiF : Integrable F P := (envelopeDiff_memLp o (scaled_population_lip p hη) hm hx
    (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hlk)).integrable (by norm_num)
  filter_upwards [hpre,condExp_indicator hiF hE] with w hw' he
  intro hwe
  rw [he,indicator_of_mem hwe] at hw'
  exact hw'.trans (one_profile hd hw hK hL)
end LastIterate.Spectral
