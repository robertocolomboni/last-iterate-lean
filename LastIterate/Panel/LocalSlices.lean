module

public import LastIterate.Panel.Local
public import LastIterate.Tracking.DissStopped

/-! # Locality on predictable prescription cells -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real

variable {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit mΩ in
/-- Restricted observation of an independent row does not expose the rest
of a bank. On a measurable cell where f=g, a set known using f becomes
measurable using g after intersecting with that cell. -/
theorem trace_sup_comap {S : Type*} [mS : MeasurableSpace S] {I : Set Ω} (hI : MeasurableSet[m] I)
    {f g : Ω → S} (he : EqOn f g I) (B : Set Ω) (hB : MeasurableSet[m ⊔ mS.comap f] B) :
    MeasurableSet[m ⊔ mS.comap g] (I∩B) := by
  let L := m ⊔ mS.comap g
  have hi : MeasurableSet[L] I := (show m≤L from le_sup_left) _ hI
  let N : MeasurableSpace Ω := {
    MeasurableSet' := fun T ↦ MeasurableSet[L] (I∩T)
    measurableSet_empty := by simpa only [inter_empty] using (@MeasurableSet.empty Ω L)
    measurableSet_compl := fun T h ↦ by
      have h' := hi.diff h
      convert h' using 1; ext ω; tauto_set
    measurableSet_iUnion := fun T h ↦ by rw [inter_iUnion];exact MeasurableSet.iUnion h }
  have hN : m⊔mS.comap f ≤ N := sup_le (fun T h ↦ hi.inter ((show m≤L from le_sup_left) _ h)) (by
    rintro _ ⟨T,hT,rfl⟩
    change MeasurableSet[L] (I∩f ⁻¹' T)
    have hfg : I∩f ⁻¹' T = I∩g ⁻¹' T := by
      ext ω
      by_cases hh:ω∈I
      · simp [hh,he hh]
      · simp [hh]
    rw [hfg]; exact hi.inter ((show mS.comap g≤L from le_sup_right) _ ⟨T,hT,rfl⟩))
  exact hN _ hB

theorem stopped_cell_measurable (ℱ : Filtration ℕ mΩ) {σ : Ω → ℕ}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω:WithTop ℕ))) {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S)
    (s:ℕ) : MeasurableSet[ℱ s] (S∩{ω | σ ω=s}) := by
  have hh := (hσ.measurableSet_inter_eq_iff S s).mp (hS.inter (hσ.measurableSet_eq_of_countable' _))
  simpa using hh

theorem future_known_stopping (ℱ : Filtration ℕ mΩ) {σ τ : Ω → ℕ}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω:WithTop ℕ))) (hτ : Measurable[hσ.measurableSpace] τ) (hle : ∀ω,σ ω≤τ ω) :
    IsStoppingTime ℱ (fun ω ↦ (τ ω:WithTop ℕ)) := by
  apply isStoppingTime_of_measurableSet_eq
  intro t
  have h := (hτ (measurableSet_singleton t)).2 t
  have he : τ ⁻¹' {t} ∩ {ω | (σ ω:WithTop ℕ) ≤ t} = {ω | (τ ω:WithTop ℕ)=t} := by
    ext ω; simp
    exact fun hx ↦ hx ▸ hle ω
  change MeasurableSet[ℱ t] (τ ⁻¹' {t} ∩ {ω | (σ ω:WithTop ℕ) ≤ t}) at h
  rwa [he] at h

theorem query_at_slice [MeasurableSpace E] (ℱ : Filtration ℕ mΩ) {τ : Ω → ℕ}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω:WithTop ℕ))) (t:ℕ) (x : Ω → E)
    (hx : Measurable[hτ.measurableSpace] x) (x₀:E) :
    Measurable[ℱ t] (fun ω ↦ if τ ω=t then x ω else x₀) := by
  classical
  have hT : MeasurableSet[ℱ t] {ω | τ ω=t} := by simpa using hτ.measurableSet_eq_of_countable t
  intro T hTm
  have hs := stopped_cell_measurable ℱ hτ (hx hTm) t
  by_cases hi : x₀∈T
  · have he : (fun ω ↦ if τ ω=t then x ω else x₀) ⁻¹' T = (x ⁻¹' T ∩ {ω | τ ω=t}) ∪ {ω | τ ω=t}ᶜ := by
      ext ω; by_cases hh : τ ω=t <;> simp [hh,hi]
    rw [he];exact hs.union hT.compl
  · have he : (fun ω ↦ if τ ω=t then x ω else x₀) ⁻¹' T = x ⁻¹' T ∩ {ω | τ ω=t} := by
      ext ω; by_cases hh : τ ω=t <;> simp [hh,hi]
    rw [he];exact hs

/-- Markov on a predictable cell using a conditional moment estimate
valid only there. No full-space or regular conditional law is assumed. -/
theorem masked_moment_tail (hm : m≤mΩ) {I : Set Ω} (hI : MeasurableSet[m] I)
    {X : Ω → ℝ} (hmX : Measurable X) (h₀ : ∀ ω,0≤X ω) {b u:ℝ} (hb:0<b) (hu:0<u)
    (hIn : Integrable (fun ω ↦ (X ω)^u) P)
    (h : ∀ᵐ ω ∂P,ω∈I → P[fun w ↦ (X w)^u|m] ω ≤ b^u) :
    CondSmall P m (I∩{ω | exp 1*b ≤ X ω}) (exp (-u)) := by
  let Y := I.indicator X
  have he : (fun ω ↦ (Y ω)^u) = I.indicator (fun ω ↦ (X ω)^u) := by
    funext ω;by_cases hh : ω∈I <;> simp [Y,hh,zero_rpow hu.ne']
  have hYa : ∀ ω,0≤Y ω := indicator_nonneg (fun ω _ ↦ h₀ ω)
  have hi : Integrable (fun ω ↦ (Y ω)^u) P := he ▸ hIn.indicator (hm _ hI)
  have hc : P[fun ω ↦ (Y ω)^u|m] ≤ᵐ[P] fun _ ↦ b^u := by
    rw [he]
    filter_upwards [h,condExp_indicator hIn hI] with ω hω heq
    rw [heq]; by_cases hh:ω∈I
    · simpa [hh] using hω hh
    · simp [hh,rpow_nonneg hb.le]
  have hmark := condExp_moment_tail (hmX.indicator (hm _ hI)) hYa hb hu hi hc
  have hE : {ω | exp 1*b ≤ Y ω} = I∩{ω | exp 1*b ≤ X ω} := by
    ext ω;by_cases hh:ω∈I <;> simp [Y,hh,not_le.mpr (mul_pos (exp_pos _) hb)]
  exact hE ▸ hmark

end LastIterate.Panel
