module
public import LastIterate.Spectral.PaddingData
public import LastIterate.Localization.Updates
/-! A true extension of any finite learner by a chosen number of exact
sample proximal steps on an independent iid block. There are no assumptions
on the original path or samples beyond the original finite horizon. -/
@[expose] public section
namespace LastIterate.Spectral.Padding
open Set MeasureTheory ProbabilityTheory Filter
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} {η G : ℝ} {H : Set E} {loss : E → Z → ℝ}
    {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}

noncomputable def path (W : ℕ → Ω → H) (z : ℕ → Ω → Z) (n r : ℕ) (T : H × Z → H) :
    ℕ → Ω × (Fin r → Z) → H
  | 0 => W 0 ∘ Prod.fst
  | t+1 => if t<n then W (t+1) ∘ Prod.fst else fun q ↦ T (path W z n r T t q,observations z n r t q)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] mΩ mZ in
theorem path_before (W : ℕ → Ω → H) (z : ℕ → Ω → Z) (n r : ℕ) (T : H × Z → H)
    {t : ℕ} (ht : t≤n) : path W z n r T t=W t ∘ Prod.fst := by
  cases t with
  | zero => rfl
  | succ t => simp only [path,ite_eq_left (show t<n by omega)]

theorem exists_extension (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hη : 0<η) (hG : 0≤G) (hH : Convex ℝ H) (hc : IsClosed H) (r : ℕ) :
    let ν := extraLaw μ r
    ∃ (seed' : InitialInformation (Ω × (Fin r → Z))) (W' : ℕ → Ω × (Fin r → Z) → H)
      (z' : ℕ → Ω × (Fin r → Z) → Z)
      (ext : FiniteSampleRun (P.prod ν) μ H loss η G (n+r) x₀ seed' W' z'),
      (∀ t≤n,W' t=W t ∘ Prod.fst) ∧ (∀ t≤n,ext.filtration t=(run.filtration t).comap Prod.fst) ∧
      (∀ t<n,z' t=z t ∘ Prod.fst) ∧ (∀ t,n≤t → t<n+r → ∀ q,
        ProximalModelStep H η G (W' t q) (W' (t+1) q) (fun x ↦ loss x (z' t q)) (fun x ↦ loss x (z' t q))) := by
  intro ν
  obtain ⟨T,hT,hstep⟩ := Localization.sample_prox p hc hH ⟨_,x₀.2⟩ hη hG
  let z' := observations z n r
  let W' := path W z n r T
  let seed' := seed.pullback (Prod.fst : Ω × (Fin r → Z) → Ω)
  let hist := sampleHistory seed'.field (fun i : Fin (n+r) ↦ mZ.comap (z' i.val))
  have hm {s t : ℕ} (hst : s≤t) : hist s≤hist t := by
    apply sup_le_sup_left;apply iSup_mono;intro i
    exact iSup_le fun h ↦ le_iSup_of_le (h.trans_le hst) le_rfl
  have hpre {t} (ht : t≤n) : W' t=W t ∘ Prod.fst := path_before W z n r T ht
  have hfield {t} (ht : t≤n) : hist t=(run.filtration t).comap Prod.fst := history_eq seed z n r t ht
  have hobs {t} (ht : t<n) : z' t=z t ∘ Prod.fst := by funext q;simp [z',observations,ht]
  have hnext (t) (ht : n≤t) (q) :
      ProximalModelStep H η G (W' t q) (W' (t+1) q) (fun x ↦ loss x (z' t q)) (fun x ↦ loss x (z' t q)) := by
    change ProximalModelStep H η G (W' t q) (path W z n r T (t+1) q) _ _
    rw [path,ite_eq_right (not_lt.mpr ht)];exact hstep (W' t q,z' t q)
  obtain ⟨hzm,hi,hl,hsd⟩ := obs_data run r
  have hme {t} (ht : t≤n+r) : Measurable[hist t] (W' t) := by
    by_cases htn : t≤n
    · rw [hfield htn,hpre htn]
      exact (run.adapted t htn).comp (Measurable.of_comap_le le_rfl)
    · induction t with
      | zero => omega
      | succ t ih =>
        have hcur : Measurable[hist t] (W' t) := by
          by_cases h : t≤n
          · rw [hfield h,hpre h];exact (run.adapted t h).comp (Measurable.of_comap_le le_rfl)
          · exact ih (by omega) h
        have hz : Measurable[hist (t+1)] (z' t) := Measurable.of_comap_le
          (le_sup_of_le_right (le_iSup_of_le (⟨t,by omega⟩ : Fin (n+r)) (le_iSup_of_le t.lt_succ_self le_rfl)))
        change Measurable[hist (t+1)] (path W z n r T (t+1))
        rw [path,ite_eq_right (show ¬t<n by omega)]
        exact hT.comp ((hcur.mono (hm t.le_succ) le_rfl).prodMk hz)
  have hpull := run.pullback (measurePreserving_fst (ν := ν))
  have ext : FiniteSampleRun (P.prod ν) μ H loss η G (n+r) x₀ seed' W' z' := by
    refine ⟨hpull.seed_le,hzm,hi,hl,hsd,hpull.initial,fun _ ht ↦ hme ht,?_⟩
    filter_upwards [hpull.steps] with q hq
    intro t ht x hx
    by_cases htn : t<n
    · dsimp only
      rw [hpre htn.le,hpre (show t+1≤n from htn),hobs htn]
      exact hq t htn x hx
    · exact one_step hη (hnext t (le_of_not_gt htn) q) hx
  exact ⟨seed',W',z',ext,fun _ ht ↦ hpre ht,fun _ ht ↦ hfield ht,fun _ ht ↦ hobs ht,
    fun t ht _ ↦ hnext t ht⟩

end LastIterate.Spectral.Padding

