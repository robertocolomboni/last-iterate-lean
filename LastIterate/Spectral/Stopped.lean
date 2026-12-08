module
public import LastIterate.Spectral.UniformGap
public import Mathlib.Data.Nat.Pairing
/-! The boxed conditional spectral cut, for a true stopping-time start
and two positive integers chosen using exactly that history. -/
public section
namespace LastIterate.Spectral
open Real Set MeasureTheory Filter ProbabilityTheory Refinement
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem stopped_from_fixed (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (B : ℕ → ℕ → ℕ → ℝ) (hbound : ∀ s h l,0<h → 0<l → s+h≤n →
      ∀ᵐ w ∂P,P[value o η W (s+h) l|run.filtration s] w-value o η W s (h+l) w≤B s h l)
    (σ h l : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w:WithTop ℕ)))
    (hm : Measurable[hσ.measurableSpace] h) (lm : Measurable[hσ.measurableSpace] l)
    (hh : ∀ w,0<h w) (hl : ∀ w,0<l w) (hn : ∀ w,σ w+h w≤n) :
    ∀ᵐ w ∂P,P[fun u ↦ value o η W (σ u+h u) (l u) u-value o η W (σ u) (h u+l u) u|hσ.measurableSpace] w≤
      B (σ w) (h w) (l w) := by
  let F := run.filtration
  let V := value o η W
  let K w := Nat.pair (h w) (l w)
  let valid (s e : ℕ) := 0<e.unpair.1 ∧ 0<e.unpair.2 ∧ s+e.unpair.1≤n
  let I := {i : ℕ×ℕ // valid i.1 i.2}
  let A (s e : ℕ) := V (s+e.unpair.1) e.unpair.2 - V s (e.unpair.1+e.unpair.2)
  have hK : Measurable[hσ.measurableSpace] K :=
    (measurable_of_countable (f:=fun a : ℕ×ℕ ↦ Nat.pair a.1 a.2)).comp (hm.prodMk lm)
  have hv w : valid (σ w) (K w) := by simpa only [valid,K,Nat.unpair_pair] using And.intro (hh w) ⟨hl w,hn w⟩
  have hVm s j (hs : s≤n) (hj : 0<j) : Measurable[F s] (V s j) := by
    have ha := mul_pos hη (Nat.cast_pos.mpr hj : 0<(j:ℝ))
    change Measurable[F s] (fun w ↦ envelopeAt o (W s w) (η*j))
    simp only [envelopeAt,dite_eq_left ha]
    exact (feasible_moreau_measurable p o ha).comp (run.adapted s hs)
  have hAm s e (he : valid s e) : Measurable (A s e) :=
    ((hVm _ _ he.2.2 he.2.1).mono (F.le _) le_rfl).sub ((hVm _ _ (by have := he.2.2;omega)
      (by have := he.1;omega)).mono (F.le _) le_rfl)
  have hAi s e (he : valid s e) : Integrable (A s e) P := (value_integrable run p o hη he.2.2 he.2.1).sub
    (value_integrable run p o hη (show s≤n by have := he.2.2;omega) (by have := he.1;omega))
  have hsel : Measurable (fun w ↦ A (σ w) (K w) w) := by
    intro D hD
    have eq : (fun w ↦ A (σ w) (K w) w) ⁻¹' D=⋃ i : I, {w|σ w=i.1.1} ∩ K ⁻¹' {i.1.2} ∩ A i.1.1 i.1.2 ⁻¹' D := by
      ext w;constructor
      · exact fun hw ↦ mem_iUnion.mpr ⟨⟨(σ w,K w),hv w⟩,⟨rfl,rfl⟩,hw⟩
      · intro hw
        obtain ⟨i,⟨h₁,h₂⟩,hz⟩ := mem_iUnion.mp hw
        change A (σ w) (K w) w∈D
        rwa [show σ w=i.1.1 from h₁,show K w=i.1.2 from h₂]
    rw [eq]
    exact MeasurableSet.iUnion fun i ↦ ((hσ.measurableSpace_le _ (show MeasurableSet[hσ.measurableSpace] {w|σ w=i.1.1} by
      simpa using hσ.measurableSet_eq_of_countable' i.1.1)).inter ((hK.mono hσ.measurableSpace_le le_rfl) (measurableSet_singleton _))).inter (hAm _ _ i.2 hD)
  have hI : Integrable (fun w ↦ A (σ w) (K w) w) P := (integrable_const (3*η*n)).mono' hsel.aestronglyMeasurable <| by
    filter_upwards [gap_uniform run p o hη] with w he
    simp only [A,K,Nat.unpair_pair,Pi.sub_apply,Real.norm_eq_abs]
    exact (he _ _ _ (hl w) (hn w)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by have := hn w;omega)) (by positivity))
  have hcond := condExp_selected_window F hσ hK A valid hv hAi hI
  have hb (i : I) : ∀ᵐ w ∂P,P[A i.1.1 i.1.2|F i.1.1] w≤B i.1.1 i.1.2.unpair.1 i.1.2.unpair.2 := by
    obtain ⟨⟨s,e⟩,hh',hl',hn'⟩ := i
    let j := e.unpair.1
    let a := e.unpair.2
    change 0<j at hh'
    change 0<a at hl'
    change s+j≤n at hn'
    have hi := value_integrable run p o hη (show s≤n by omega) (show 0<j+a by omega)
    have he := condExp_sub (value_integrable run p o hη hn' hl') hi (F s)
    have hself := condExp_of_stronglyMeasurable (F.le s) (hVm s (j+a) (by omega) (by omega)).stronglyMeasurable hi
    filter_upwards [he,hbound s j a hh' hl' hn'] with w he hw
    change P[A s e|F s] w=(P[V (s+j) a|F s]-P[V s (j+a)|F s]) w at he
    rw [he,hself,Pi.sub_apply];exact hw
  filter_upwards [hcond,ae_all_iff.mpr hb] with w he hw
  simpa only [A,K,Nat.unpair_pair,Pi.sub_apply] using he.le.trans (hw ⟨(σ w,K w),hv w⟩)

theorem spectral_cut (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hd : 0<d)
    (σ h l : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w:WithTop ℕ)))
    (hm : Measurable[hσ.measurableSpace] h) (lm : Measurable[hσ.measurableSpace] l)
    (hh : ∀ w,0<h w) (hl : ∀ w,0<l w) (hn : ∀ w,σ w+h w≤n) :
    ∀ᵐ w ∂P,P[fun u ↦ value o η W (σ u+h u) (l u) u-value o η W (σ u) (h u+l u) u|hσ.measurableSpace] w≤
      η*cutConstant*profile d (log (1+(h w:ℝ)/l w)) := by
  have z := stopped_from_fixed run p o hη (fun _ b a ↦ η*cutConstant*profile d (log (((b+a:ℕ):ℝ)/a)))
    (fun _ _ _ ↦ spectral_fixed run p o hη hd) σ h l hσ hm lm hh hl hn
  filter_upwards [z] with w hw
  convert hw using 3
  push_cast
  rw [add_div,div_self (Nat.cast_ne_zero.mpr (hl w).ne'),add_comm]
end LastIterate.Spectral
