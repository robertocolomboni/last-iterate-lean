module

public import LastIterate.Cross.ProductRun
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.IdentDistrib

/-! An actual finite independent bank, with one row for every pair of
comparison number and positive smallest lag up to the horizon. Older
rows, even if fully revealed, are independent of the current row jointly
with the whole learner trajectory. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory ProbabilityTheory

abbrev BankIndex (m n : ℕ) := Fin m × Fin n
abbrev Bank (m n r : ℕ) := BankIndex m n → Fin r → ℕ

@[expose] noncomputable def lagLaw (b : ℕ) : Measure ℕ :=
  uniformOn (Finset.Ico b (2*b) : Set ℕ)

theorem lagLaw_probability {b : ℕ} (hb : 0<b) : IsProbabilityMeasure (lagLaw b) :=
  isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨b,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩

@[expose] noncomputable def rowLaw (Q r t : ℕ) : Measure (Fin r → ℕ) :=
  Measure.pi (fun b : Fin r ↦ lagLaw (t*Q^b.val))

theorem rowLaw_probability {Q t : ℕ} (r : ℕ) (hQ : 0<Q) (ht : 0<t) : IsProbabilityMeasure (rowLaw Q r t) := by
  let (i : Fin r) : IsProbabilityMeasure (lagLaw (t*Q^i.val)) := lagLaw_probability (Nat.mul_pos ht (pow_pos hQ _))
  dsimp only [rowLaw]
  infer_instance

@[expose] noncomputable def bankLaw (Q m n r : ℕ) : Measure (Bank m n r) :=
  Measure.pi (fun i : BankIndex m n ↦ rowLaw Q r (i.2.val+1))

theorem bankLaw_probability {Q : ℕ} (m n r : ℕ) (hQ : 0<Q) : IsProbabilityMeasure (bankLaw Q m n r) := by
  let (i : BankIndex m n) : IsProbabilityMeasure (rowLaw Q r (i.2.val+1)) := rowLaw_probability _ hQ (by omega)
  dsimp only [bankLaw]
  infer_instance

variable {Ω ι B : Type*} [mΩ : MeasurableSpace Ω] [mB : MeasurableSpace B] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : ι → Measure B) [∀ i,IsProbabilityMeasure (ν i)]

@[expose] def bankRow (i : ι) (ω : Ω × (ι → B)) : B := ω.2 i
@[expose, instance_reducible] def priorBank (stage : ι → ℕ) (s : ℕ) : MeasurableSpace (Ω × (ι → B)) :=
  ⨆ i : ι, ⨆ (_ : stage i < s), mB.comap (bankRow i)

omit [Fintype ι] in
theorem bankRow_measurable (i : ι) : Measurable (bankRow (Ω := Ω) (B := B) i) :=
  (measurable_pi_apply i).comp measurable_snd

theorem bankRow_law (i : ι) : HasLaw (bankRow (Ω := Ω) i) (ν i) (P.prod (Measure.pi ν)) :=
  ((measurePreserving_eval ν i).comp (measurePreserving_snd (μ := P))).hasLaw

theorem bankRow_joint : iIndepFun (bankRow (Ω := Ω) (B := B)) (P.prod (Measure.pi ν)) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (bankRow_measurable j).aemeasurable)).mpr
  change (P.prod (Measure.pi ν)).map Prod.snd = Measure.pi (fun j : ι ↦ (P.prod (Measure.pi ν)).map (bankRow j))
  simp_rw [fun j ↦ (bankRow_law (P := P) ν j).map_eq]
  exact (measurePreserving_snd (μ := P) (ν := Measure.pi ν)).map_eq

omit mΩ [Fintype ι] in
theorem priorBank_le_snd (stage : ι → ℕ) (s : ℕ) :
    priorBank (Ω := Ω) (B := B) stage s ≤ (inferInstance : MeasurableSpace (ι → B)).comap Prod.snd := by
  apply iSup_le
  intro i
  apply iSup_le
  intro _
  change mB.comap ((Function.eval i : (ι→B) → B) ∘ (Prod.snd : Ω × (ι→B) → _)) ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

theorem priorBank_independent (stage : ι → ℕ) (s : ℕ) :
    Indep (priorBank (Ω := Ω) (B := B) stage s) (mΩ.comap Prod.fst) (P.prod (Measure.pi ν)) := by
  have hfull : Indep (mΩ.comap Prod.fst) ((inferInstance : MeasurableSpace (ι → B)).comap Prod.snd)
      (P.prod (Measure.pi ν)) := indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  exact indep_of_indep_of_le hfull.symm (priorBank_le_snd stage s) le_rfl

theorem bankRow_fresh (stage : ι → ℕ) (i : ι) :
    Indep (mΩ.comap Prod.fst ⊔ priorBank (Ω := Ω) (B := B) stage (stage i))
      (mB.comap (bankRow i)) (P.prod (Measure.pi ν)) := by
  let Y := fun j : ι ↦ mB.comap (bankRow (Ω := Ω) j)
  let g := fun k : Option ι ↦ k.elim (mΩ.comap (Prod.fst : Ω × (ι → B) → Ω)) Y
  have hfull : Indep (mΩ.comap Prod.fst) ((inferInstance : MeasurableSpace (ι → B)).comap Prod.snd)
      (P.prod (Measure.pi ν)) := indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hind : Indep (mΩ.comap Prod.fst) (⨆ j,Y j) (P.prod (Measure.pi ν)) := by
    refine indep_of_indep_of_le hfull le_rfl (iSup_le fun j ↦ ?_)
    change mB.comap ((Function.eval j : (ι→B) → B) ∘ (Prod.snd : Ω × (ι→B) → _)) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply j).comap_le
  have hg : iIndep g (P.prod (Measure.pi ν)) := iIndep_with_seed (bankRow_joint (P := P) ν).iIndep hind
  let left : Set (Option ι) := {k | k.elim True (fun j ↦ stage j<stage i)}
  have hdis : Disjoint left ({some i} : Set (Option ι)) := by
    apply Set.disjoint_left.mpr
    rintro k hk (he : k=some i)
    subst k
    exact lt_irrefl (stage i) (show stage i<stage i from hk)
  have hle k : g k ≤ (inferInstance : MeasurableSpace (Ω × (ι → B))) := by
    cases k with
    | none => exact measurable_fst.comap_le
    | some j => exact (bankRow_measurable j).comap_le
  apply indep_of_indep_of_le (indep_iSup_of_disjoint hle hg hdis)
  · apply sup_le
    · exact le_iSup_of_le none (le_iSup_of_le (show none∈left from trivial) le_rfl)
    · exact iSup_le fun j ↦ iSup_le fun hj ↦ le_iSup_of_le (some j) (le_iSup_of_le (show some j∈left from hj) le_rfl)
  · exact le_iSup_of_le (some i) (le_iSup_of_le (mem_singleton (some i)) le_rfl)

end LastIterate.Cross
