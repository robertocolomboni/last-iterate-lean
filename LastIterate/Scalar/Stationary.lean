module
public import LastIterate.Scalar.Pullback
public import Mathlib.Probability.Independence.InfinitePi

/-! The stationary law is the pushforward of the actual iid past, and its
independence from the fresh coordinate is proved on a two-sided stream. -/
@[expose] public section
namespace LastIterate.Scalar.Backward
open Set MeasureTheory ProbabilityTheory
variable {Z : Type*}
def past (t : ℤ) (ω : ℤ → Z) (j : ℕ) := ω (t-(j:ℤ))
variable [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
noncomputable abbrev stream (ι : Type*) := Measure.infinitePi (fun _ : ι ↦ μ)

theorem past_meas (t : ℤ) : Measurable (past (Z:=Z) t) := Measurable.of_eval fun i ↦ measurable_pi_apply (t-(i:ℤ))

theorem past_law (t : ℤ) : (stream μ ℤ).map (past t) = stream μ ℕ :=
  Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : ℤ ↦ μ) (f:=fun n : ℕ ↦ t-(n:ℤ))
    (by intro i j h; change t-(i:ℤ)=t-(j:ℤ) at h; omega)

theorem past_independent (t : ℤ) : IndepFun (past t) (fun ω : ℤ → Z ↦ ω (t+1)) (stream μ ℤ) := by
  let m (i : ℤ) := (inferInstance : MeasurableSpace Z).comap (fun ω : ℤ → Z ↦ ω i)
  have hi : iIndep m (stream μ ℤ) := iIndepFun_infinitePi (X:=fun (_:ℤ) (z:Z) ↦ z) (fun _ ↦ measurable_id)
  have hd : Disjoint (Iic t) ({t+1} : Set ℤ) := by
    apply disjoint_left.mpr; rintro i hi h; obtain rfl : i=t+1 := h; exact (by omega : ¬ t+1≤t) hi
  have hI := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply (X:=fun _:ℤ ↦ Z) i).comap_le) hi hd
  apply indep_of_indep_of_le hI
  · change MeasurableSpace.comap (fun (ω : ℤ → Z) (i : ℕ) ↦ ω (t-(i:ℤ))) MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.comap_process_pi (fun (i : ℕ) (ω : ℤ → Z) ↦ ω (t-(i:ℤ)))]
    exact iSup_le fun i ↦ le_iSup_of_le (t-(i:ℤ))
      (le_iSup_of_le (show t-(i:ℤ)∈Iic t by change t-(i:ℤ)≤t; omega) le_rfl)
  · exact le_iSup_of_le (t+1) (le_iSup_of_le (mem_singleton _) le_rfl)

variable {μ} {a b : ℝ} {loss : ℝ → Z → ℝ} {L : Z → ℝ}
theorem stationary_law (l : MomentLoss a b μ loss L) (η : ℝ) (p top : Ivl a b) (htop : ∀ x,x≤top) :
    ∃ π : Measure (Ivl a b), IsProbabilityMeasure π ∧ (∀ᵐ x ∂π, p≤x) ∧
      (π.prod μ).map (fun q ↦ l.map η p q.1 q.2) = π := by
  let T := l.map η p
  let X := limit T top
  have hX : Measurable X := limit_meas (l.map_measurable η p) top
  let π := (stream μ ℕ).map X
  have hπ : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hXm (t : ℤ) : Measurable (fun ω ↦ X (past t ω)) := hX.comp (past_meas t)
  have hπt (t : ℤ) : (stream μ ℤ).map (fun ω ↦ X (past t ω)) = π := by
    change (stream μ ℤ).map (X ∘ past t) = π
    rw [← Measure.map_map hX (past_meas t),past_law]
  have hY : Measurable (fun ω : ℤ → Z ↦ ω 1) := measurable_pi_apply _
  have hYlaw : (stream μ ℤ).map (fun ω : ℤ → Z ↦ ω 1) = μ := Measure.infinitePi_map_eval _ _
  have hI : IndepFun (fun ω ↦ X (past 0 ω)) (fun ω : ℤ → Z ↦ ω 1) (stream μ ℤ) :=
    (past_independent μ 0).comp hX measurable_id
  have hj := hI.map_prod_eq_prod_map_map (hXm 0).aemeasurable hY.aemeasurable
  rw [hπt,hYlaw] at hj
  have he (ω : ℤ → Z) : X (past 1 ω) = T (X (past 0 ω)) (ω 1) := by
    have ht : tail (past 1 ω) = past 0 ω := by
      funext i; change ω (1-((i+1:ℕ):ℤ))=ω (0-(i:ℤ)); congr 1; omega
    have hh := shift l η p top htop (past 1 ω)
    rw [ht] at hh
    simpa only [past,Nat.cast_zero,sub_zero] using hh
  refine ⟨π,hπ,?_,?_⟩
  · exact (ae_map_iff hX.aemeasurable (measurableSet_Ici (a:=p))).mpr (.of_forall (floor_le (htop p) (l.floor_le η p)))
  · rw [← hj,Measure.map_map (l.map_measurable η p) ((hXm 0).prodMk hY)]
    exact (congrArg (Measure.map · (stream μ ℤ)) (funext fun ω ↦ (he ω).symm)).trans (hπt 1)

end LastIterate.Scalar.Backward
