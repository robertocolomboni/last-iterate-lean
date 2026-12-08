module

public import LastIterate.Signs.RowDensity
public import LastIterate.Signs.RowScale

/-! # Positive projections of independent vectors (`sign:rows`) -/
public section
namespace LastIterate.Signs

universe u
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

/-- Number of actual sample rows reaching the row-specific threshold. -/
@[expose] noncomputable def positiveRowCount {Ω : Type*} [MeasurableSpace Ω] {m q : ℕ}
    (P : Measure Ω) (Y : Fin m → Ω → RowVector q) (γ : ℝ) (v : RowVector q) (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i ↦ γ*projectionMass P (Y i) v ≤ ⟪v,Y i ω⟫)).card

/-- Manuscript `sign:rows`: a common measurable exceptional event for all
directions in an arbitrary deterministic V. The constants are chosen before
the dimension, row count, laws or sample space. Only the source's per-row
success and positive denominators are required; there is no uniform success
or identically-distributed hypothesis. -/
theorem sign_rows {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ) :
    ∃ γ₁ c₁ C₁ : ℝ, 0 < γ₁ ∧ 0 < c₁ ∧ 0 < C₁ ∧
      ∀ {m q : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {Y : Fin m → Ω → RowVector q} (_ : iIndepFun Y P) (_ : ∀ i, Integrable (Y i) P)
        (V : Set (RowVector q)) (_ : C₁*((q:ℝ)+1) ≤ m)
        (_ : ∀ v ∈ V, ∀ i, 0 < projectionMass P (Y i) v)
        (_ : ∀ v ∈ V, ∀ i, p ≤ P.real {ω | γ*projectionMass P (Y i) v ≤ ⟪v,Y i ω⟫}),
        ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ Real.exp (-c₁*m) ∧
          ∀ ω ∉ B, ∀ v ∈ V, p*m/4 ≤ positiveRowCount P Y γ₁ v ω := by
  classical
  rcases le_or_gt p 1 with hp1 | hp1
  · obtain ⟨M,hM,hcopy⟩ := exists_reference_count hp hp1
    let _ : NeZero M := ⟨hM.ne'⟩
    obtain ⟨C,hC,hscale⟩ := exists_row_sample_scale hp hM
    let θ := γ/(16*(M:ℝ)/p)
    have hθ : 0 < θ := by dsimp [θ]; positivity
    refine ⟨θ*γ,p^2/64,C,mul_pos hθ hγ,by positivity,hC,?_⟩
    intro m q Ω mΩ P hP Y hI hi V hm hpos hsuccess
    obtain ⟨hm0,hlarge,hfinal⟩ := hscale hm
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨∅,MeasurableSet.empty,by simp only [measureReal_empty]; exact (Real.exp_pos _).le,?_⟩
      intro ω _ v hv
      have he : v = 0 := by ext j; exact Fin.elim0 j
      have h := hpos v hv ⟨0,hm0⟩
      simp [projectionMass, he] at h
    let μ (i : Fin m) := P.map (Y i)
    have hY (i) : HasLaw (Y i) (μ i) P := hasLaw_map (hi i).aemeasurable
    let _ (i : Fin m) : IsProbabilityMeasure (μ i) :=
      (Measure.isProbabilityMeasure_map_iff (hi i).aemeasurable).mpr inferInstance
    have hiμ (i) : Integrable id (μ i) :=
      (integrable_map_measure aestronglyMeasurable_id (hi i).aemeasurable).mpr (hi i)
    have hmass (i) (w : RowVector q) : projectionMass P (Y i) w = projectionMass (μ i) id w :=
      (hY i).integral_comp (continuous_abs.measurable.comp (innerSL ℝ w).continuous.measurable).aestronglyMeasurable
    obtain ⟨D,hD,hdet⟩ := countable_failure_directions V (θ*γ) μ hiμ (p*m/4)
    let _ : Countable D := hD.to_subtype
    let v (k : D) : RowVector q := k.val.val
    have hpos' (i) (k : D) : 0 < projectionMass (μ i) id (v k) := by
      rw [← hmass]
      exact hpos _ k.val.property i
    have hsuccess' (i) (k : D) :
        p ≤ (μ i).real {x | γ*projectionMass (μ i) id (v k) ≤ ⟪v k,x⟫} := by
      have he := (hY i).measureReal_eq (p := fun x ↦ γ*projectionMass (μ i) id (v k) ≤ ⟪v k,x⟫)
        (measurableSet_le measurable_const (innerSL ℝ (v k)).continuous.measurable)
      rw [← he, ← hmass]
      exact hsuccess _ k.val.property i
    let F := {x : Fin m → RowVector q | ∃ k, originalCount (θ*γ) μ x (v k) < p*m/4}
    have hF : MeasurableSet F := by
      dsimp [F]
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion (fun _ ↦ measurableSet_lt (measurable_originalCount ..) measurable_const)
    have htail : (Measure.pi μ).real F ≤ Real.exp (-(p^2/64)*m) :=
      (original_rows_countable_bound μ v hiμ hp hγ hm0 hcopy hpos' hsuccess' hlarge).trans (hfinal hq)
    let Yall (ω : Ω) (i : Fin m) := Y i ω
    have hyall : HasLaw Yall (Measure.pi μ) P := hI.hasLaw_pi hY
    have hFpre : NullMeasurableSet (Yall ⁻¹' F) P := hyall.aemeasurable.nullMeasurable hF
    obtain ⟨B,hB,hBm,hBe⟩ := hFpre.exists_measurable_superset_ae_eq
    refine ⟨B,hBm,(measureReal_congr hBe).le.trans ((hyall.measureReal_eq (p := (· ∈ F)) hF).le.trans htail),?_⟩
    intro ω hw w hwV
    have hge : p*m/4 ≤ originalCount (θ*γ) μ (Yall ω) w := by
      by_contra! hh
      exact hw (hB ((hdet _).mp ⟨w,hwV,hh⟩))
    simpa only [originalCount, Yall, positiveRowCount, ← hmass, Finset.sum_boole] using hge
  · refine ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,?_⟩
    intro m q Ω mΩ P hP Y _ _ V hm _ hsucc
    have hm' : 0 < m := by
      have h0 : (0:ℝ) < m := by linarith only [hm, Nat.cast_nonneg (α := ℝ) q]
      exact_mod_cast h0
    refine ⟨∅,MeasurableSet.empty,by simp only [measureReal_empty]; exact (Real.exp_pos _).le,?_⟩
    intro ω _ v hv
    exact False.elim (hp1.not_ge ((hsucc v hv ⟨0,hm'⟩).trans measureReal_le_one))

end LastIterate.Signs
