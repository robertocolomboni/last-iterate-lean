module
public import LastIterate.ExcursionData
/-! Cut a genuine finite learner at any earlier deterministic terminal
date: the complete history (including the seed) through that date is
unchanged, without requiring any conditions on the discarded padding. -/
public section
namespace LastIterate.Spectral
open MeasureTheory ProbabilityTheory
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [MeasurableSpace E] {P : Measure Ω} {μ : Measure Z}
    {H : Set E} {loss : E → Z → ℝ} {η G : ℝ} {n : ℕ} {x₀ : H}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}
omit mΩ in
theorem prefix_history {m : ℕ} (hm : m≤n) {t : ℕ} (ht : t≤m) :
    sampleHistory seed.field (fun i : Fin m ↦ mZ.comap (z i.val)) t =
      sampleHistory seed.field (fun i : Fin n ↦ mZ.comap (z i.val)) t := by
  change _⊔(⨆ (i : Fin m) (_ : i.val<t),mZ.comap (z i.val)) = _⊔(⨆ (i : Fin n) (_ : i.val<t),mZ.comap (z i.val))
  congr 1
  apply le_antisymm
  · exact iSup_le fun i ↦ iSup_le fun hi ↦ le_iSup_of_le (Fin.castLE hm i) (le_iSup_of_le hi le_rfl)
  · exact iSup_le fun i ↦ iSup_le fun hi ↦ le_iSup_of_le (⟨i.val,hi.trans_le ht⟩ : Fin m) (le_iSup_of_le hi le_rfl)
theorem prefix_run (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) {m : ℕ} (hm : m≤n) :
    FiniteSampleRun P μ H loss η G m x₀ seed W z := by
  let g := Fin.castLE hm
  have hi : Function.Injective g := fun i j he ↦ Fin.ext (congrArg (fun u : Fin n ↦ u.val) he)
  refine ⟨run.seed_le,fun i ↦ run.observed (g i),iIndepFun.precomp hi run.iid_independent,fun i ↦ run.law (g i),
    ?_,run.initial,?_,run.steps.mono (fun _ hh i hi ↦ hh i (hi.trans_le hm))⟩
  · apply indep_of_indep_of_le_right run.seed_independent
    exact iSup_le fun i ↦ le_iSup_of_le (g i) le_rfl
  · intro t ht; rw [prefix_history hm ht]; exact run.adapted t (ht.trans hm)

theorem prefix_field (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) {m : ℕ} (hm : m≤n) {t : ℕ} (ht : t≤m) :
    (prefix_run run hm).filtration t=run.filtration t := prefix_history hm ht
end LastIterate.Spectral
