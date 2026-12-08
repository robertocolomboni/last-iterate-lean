module

public import LastIterate.ExcursionData
public import LastIterate.FreshSample
public import Mathlib.Probability.IdentDistrib

/-! # Fresh finite suffix vectors at a predictable comparison date -/
public section
namespace LastIterate

open MeasureTheory ProbabilityTheory Set Filter

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} {H : Set E} {loss : E → Z → ℝ} {η G : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

omit [IsProbabilityMeasure P] in
/-- Independence and exact product law of an entire finite future tuple,
not merely independence of the individual next observations. -/
theorem FiniteSampleRun.fresh_block (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    {s j : ℕ} (hsj : s+j ≤ n) :
    let S := fun ω (i : Fin j) ↦ z (s+i.val) ω
    Measurable S ∧ Indep (run.filtration s) (MeasurableSpace.comap S inferInstance) P ∧
      P.map S = Measure.pi (fun _ : Fin j ↦ μ) := by
  let S (ω : Ω) (i : Fin j) := z (s+i.val) ω
  let f (i : Fin j) : Fin n := ⟨s+i.val,by omega⟩
  let m (i : Fin n) := mZ.comap (z i.val)
  let g (o : Option (Fin n)) := o.elim seed.field m
  let past : Set (Option (Fin n)) := {o | o.elim True (fun i ↦ i.val < s)}
  let future : Set (Option (Fin n)) := Set.range (fun i : Fin j ↦ some (f i))
  have hdis : Disjoint past future := by
    apply Set.disjoint_left.mpr
    rintro o ho ⟨i,rfl⟩
    change s+i.val < s at ho
    omega
  have hle (o : Option (Fin n)) : g o ≤ mΩ := by
    cases o with
    | none => exact run.seed_le
    | some i => exact measurable_iff_comap_le.mp (run.observed i)
  have hI : iIndep g P := iIndep_with_seed (mΩ := mΩ) run.iid_independent.iIndep run.seed_independent
  have hind := indep_iSup_of_disjoint hle hI hdis
  have hidx : Function.Injective f := by intro i l he; apply Fin.ext; have := congrArg Fin.val he; simpa [f] using this
  have hSmeas : Measurable S := measurable_pi_iff.mpr (fun i ↦ run.observed (f i))
  refine ⟨hSmeas,indep_of_indep_of_le hind ?_ ?_, ((run.iid_independent.precomp hidx).hasLaw_pi
    (fun i ↦ (show HasLaw (z (f i).val) μ P from ⟨(run.observed _).aemeasurable,run.law _⟩))).map_eq⟩
  · apply sup_le
    · exact le_iSup_of_le none (le_iSup_of_le (show none ∈ past from trivial) le_rfl)
    · exact iSup_le fun i ↦ iSup_le fun hi ↦ le_iSup_of_le (some i) (le_iSup_of_le (show some i ∈ past from hi) le_rfl)
  · rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le (some (f i)) (le_iSup_of_le (show some (f i) ∈ future from ⟨i,rfl⟩) le_rfl)

end LastIterate
