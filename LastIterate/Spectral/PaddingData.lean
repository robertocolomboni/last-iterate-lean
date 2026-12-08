module
public import LastIterate.Spectral.PaddingIndep
public import LastIterate.Spectral.Prefix
/-! Append r genuinely independent observations and no other initial
information. Through the old horizon the filtration is exactly the
pullback of the original seed and observation prefixes. -/
@[expose] public section
namespace LastIterate.Spectral.Padding
open Set Filter MeasureTheory ProbabilityTheory Cross
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {n : ℕ} {η G : ℝ} {H : Set E} {loss : E → Z → ℝ}
    {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z}

noncomputable def extraLaw (μ : Measure Z) (r : ℕ) : Measure (Fin r → Z) := Measure.pi (fun _ ↦ μ)
instance (r : ℕ) : IsProbabilityMeasure (extraLaw μ r) := by unfold extraLaw;infer_instance

def observations (z : ℕ → Ω → Z) (n r t : ℕ) (q : Ω × (Fin r → Z)) : Z :=
  if t<n then z t q.1 else if h : t-n<r then q.2 ⟨t-n,h⟩ else z 0 q.1

private def tag {n r : ℕ} (i : Fin (n+r)) : Option (Fin n) ⊕ Fin r :=
  if h : i.val<n then Sum.inl (some ⟨i.val,h⟩) else Sum.inr ⟨i.val-n,by have := i.2;omega⟩
private theorem tag_inj {n r : ℕ} : Function.Injective (tag (n:=n) (r:=r)) := by
  intro i j h
  by_cases hi : i.val<n <;> by_cases hj : j.val<n <;> simp only [tag,hi,hj,↓reduceDIte,Sum.inl.injEq,
    Sum.inr.injEq,Option.some.injEq,Fin.mk.injEq,reduceCtorEq] at h
  · exact Fin.ext h
  · exact Fin.ext (by omega)

omit mΩ in
theorem history_eq (seed : InitialInformation Ω) (z : ℕ → Ω → Z) (n r t : ℕ) (ht : t≤n) :
    sampleHistory (seed.pullback (Prod.fst : Ω × (Fin r → Z) → Ω)).field
      (fun i : Fin (n+r) ↦ mZ.comap (observations z n r i.val)) t =
      (sampleHistory seed.field (fun i : Fin n ↦ mZ.comap (z i.val)) t).comap Prod.fst := by
  rw [← prefix_history (show n≤n+r by omega) ht]
  simp only [sampleHistory,InitialInformation.pullback,MeasurableSpace.comap_sup,MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  congr 1
  apply iSup_congr;intro i
  apply iSup_congr;intro _
  congr 1
  funext q
  simp [observations,i.2]

theorem obs_data (run : FiniteSampleRun P μ H loss η G n x₀ seed W z) (r : ℕ) :
    let ν := extraLaw μ r
    let P' := P.prod ν
    let z' := observations z n r
    (∀ i : Fin (n+r),Measurable (z' i.val)) ∧
      iIndepFun (fun i : Fin (n+r) ↦ z' i.val) P' ∧ (∀ i : Fin (n+r), P'.map (z' i.val)=μ) ∧
      Indep (seed.pullback Prod.fst).field (⨆ i : Fin (n+r),mZ.comap (z' i.val)) P' := by
  classical
  intro ν P' z'
  let orig := run.pullback (measurePreserving_fst (ν := ν))
  let a (i : Option (Fin n)) := i.elim (seed.pullback Prod.fst).field (fun j ↦ mZ.comap (z j.val ∘ (Prod.fst : Ω × (Fin r → Z) → Ω)))
  let b (j : Fin r) := mZ.comap (bankRow (Ω:=Ω) (B:=Z) j)
  let g := Sum.elim a b
  have ho : iIndep a P' := iIndep_with_seed orig.iid_independent.iIndep orig.seed_independent
  have hb : iIndep b P' := (bankRow_joint (P:=P) (fun _ : Fin r ↦ μ)).iIndep
  have ha' (i) : a i≤mΩ.comap (Prod.fst : Ω × (Fin r → Z) → Ω) := by
    cases i with
    | none => exact MeasurableSpace.comap_mono run.seed_le
    | some j =>
      change mZ.comap (z j.val ∘ Prod.fst)≤_
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (run.observed j).comap_le
  have hb' (j) : b j≤(inferInstance : MeasurableSpace (Fin r → Z)).comap (Prod.snd : Ω × (Fin r → Z) → _) := by
    change mZ.comap ((Function.eval j : (Fin r → Z) → Z) ∘ Prod.snd)≤_
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply j).comap_le
  have hab : Indep (⨆ i,a i) (⨆ j,b j) P' := indep_of_indep_of_le
    (indepFun_prod (μ := P) (ν := ν) (measurable_id : Measurable (id:Ω→Ω)) (measurable_id : Measurable (id:(Fin r → Z)→_)))
    (iSup_le ha') (iSup_le hb')
  have hg : iIndep g P' := iIndep_sum ho hb hab
  have hobs (i : Fin (n+r)) : mZ.comap (z' i.val)=g (tag i) := by
    by_cases h : i.val<n
    · simp [tag,h,g,a,z',Function.comp_def]
      congr 1;funext q;simp [observations,h]
    · have hj : i.val-n<r := by have := i.2;omega
      simp [tag,h,g,b,z']
      congr 1;funext q;simp [observations,h,hj,bankRow]
  have hgm (k) : g k ≤ (inferInstance : MeasurableSpace (Ω × (Fin r → Z))) := by
    cases k with
    | inl i => exact (ha' i).trans measurable_fst.comap_le
    | inr j => exact (hb' j).trans measurable_snd.comap_le
  refine ⟨fun i ↦ Measurable.of_comap_le ((hobs i).symm ▸ hgm _),?_,?_,?_⟩
  · apply (iIndepFun_iff_iIndep ..).mpr
    simpa only [hobs,Function.comp_def] using iIndep.precomp tag_inj hg
  · intro i
    by_cases h : i.val<n
    · have he : z' i.val=z i.val ∘ Prod.fst := by funext q;simp [z',observations,h]
      rw [he];exact orig.law ⟨i.val,h⟩
    · have hj : i.val-n<r := by have := i.2;omega
      have he : z' i.val=bankRow (Ω:=Ω) (B:=Z) (⟨i.val-n,hj⟩ : Fin r) := by funext q;simp [z',observations,h,hj,bankRow]
      rw [he];exact (bankRow_law (P:=P) (fun _ : Fin r ↦ μ) _).map_eq
  · let left : Set (Option (Fin n) ⊕ Fin r) := {Sum.inl none}
    let right := range (tag (n:=n) (r:=r))
    have hd : Disjoint left right := by
      apply Set.disjoint_left.mpr
      rintro _ he ⟨i,rfl⟩
      change tag i=Sum.inl none at he
      unfold tag at he;split at he <;> simp at he
    apply indep_of_indep_of_le (indep_iSup_of_disjoint hgm hg hd)
    · exact le_iSup_of_le (Sum.inl none) (le_iSup_of_le (mem_singleton _) le_rfl)
    · apply iSup_le;intro i;rw [hobs]
      exact le_iSup_of_le (tag i) (le_iSup_of_le (mem_range_self i) le_rfl)

end LastIterate.Spectral.Padding

