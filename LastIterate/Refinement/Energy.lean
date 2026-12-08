module
public import LastIterate.Manuscript.MultiEnergy
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Classical RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
namespace IntervalRecords
variable {G : Filtration ℕ mΩ}
theorem separated_of_next (J : IntervalRecords G n) (w : Ω)
    (hnext : ∀ s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') →
      (∀ u,s<u → u<t → J.pick u w=none) → 2*k'≤l) :
    ∀ s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l := by
  intro s t hst l k l' k' hp hp'
  generalize he : t-s=b
  induction b using Nat.strong_induction_on generalizing s t l k l' k' with
  | ind b ih =>
    by_cases hh : ∃ u a c,s<u ∧ u<t ∧ J.pick u w=some (a,c)
    · obtain ⟨u,a,c,hs,ht,hu⟩ := hh
      have h1 := ih (u-s) (by omega) s u hs l k a c hp hu rfl
      have h2 := ih (t-u) (by omega) u t ht a c l' k' hu hp' rfl
      have hl := (J.valid _ _ _ _ hu).2.1; omega
    · apply hnext _ _ hst _ _ _ _ hp hp'
      intro u hs ht
      cases e : J.pick u w with
      | none => rfl
      | some pair => obtain ⟨a,c⟩ := pair; exact (hh ⟨u,a,c,hs,ht,e⟩).elim
end IntervalRecords

theorem energy_stopped (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (hη : 0<η) (o₀ : ProxObjective H (populationRisk μ loss)) (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,rec s≤run.filtration (mΩ:=mΩ) s⊔U)
    (hind : Indep (run.filtration (mΩ:=mΩ) n) U P)
    (J : IntervalRecords (mΩ:=mΩ) (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration (mΩ:=mΩ) (run.filtration (mΩ:=mΩ)) rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,J.pick (mΩ:=mΩ) s w=some (l,k) → τ w≤s) (hd : 0<d)
    (A K L : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hB : ∀ w,((J.dates (mΩ:=mΩ) w).card:ℝ)≤A*d)
    (hspan : ∀ w s l k,J.pick (mΩ:=mΩ) s w=some (l,k) → log ((k:ℝ)/l)≤A*d)
    (hnext : ∀ w s t,s<t → ∀ l k l' k',J.pick (mΩ:=mΩ) s w=some (l,k) → J.pick (mΩ:=mΩ) t w=some (l',k') →
      (∀ u,s<u → u<t → J.pick (mΩ:=mΩ) u w=none) → 2*k'≤l) : let := mΩ;
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    let o := scaleObjective o₀ hη
    let e := J.energy (fun j w ↦ envelopeAt o (X n w) j)
    (∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,J.pick s w=some (l,k) →
      P[fun u ↦ (rowRadius o X n j u)^2 | G s] w≤K*j ∧ P[fun u ↦ (rowRadius o X n j u)^4/(j:ℝ)^2 | G s] w≤L) →
    (P[e | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ energyConstant A K L*((d:ℝ)^2/log (exp 1*d))) ∧
      (∫ w,e w ∂P)≤energyConstant A K L*((d:ℝ)^2/log (exp 1*d)) := by
  intro _ G X o e hmom
  let hsep := fun w ↦ J.separated_of_next w (hnext w)
  let M := J.asMulti hsep
  have hh := multi_energy_stopped_tight run p hη o₀ rec hrec hU hr hind M τ hτ
    (fun s w l k hp ↦ hstart s w l k ((J.singleton_mem s l k w).mp hp))
    hd A K L hK hL
    (fun w ↦ by rw [show (∑ s∈range (n+1),(M.picks s w).card)=(J.dates w).card from J.asMulti_count hsep w];exact hB w)
    (fun w s l k hp ↦ hspan w s l k ((J.singleton_mem s l k w).mp hp))
    (fun s l k j hj hjk ↦ (hmom s l k j hj hjk).mono (fun w hw hp ↦ hw ((J.singleton_mem s l k w).mp hp)))
  simpa only [M,J.asMulti_energy hsep] using hh
end LastIterate.Refinement
