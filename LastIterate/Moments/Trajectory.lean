module
public import LastIterate.Moments.SampleObjective

/-! Finite iid record and second moments of its adapted iterates. -/
public section
namespace LastIterate.Moments
open MeasureTheory Set ProbabilityTheory Filter
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {L : Z → ℝ}
    {η : ℝ} {n : ℕ}

structure Trajectory (P : Measure Ω) (μ : Measure Z) (H : Set E) (loss : E → Z → ℝ)
    (L : Z → ℝ) (η : ℝ) (n : ℕ) (x₀ : H) (seed : InitialInformation Ω)
    (W : ℕ → Ω → H) (z : Fin n → Ω → Z) : Prop where
  seed_le : seed.field≤mΩ
  observed : ∀ i, Measurable (z i)
  iid : iIndepFun z P
  law : ∀ i, P.map (z i)=μ
  seed_independent : Indep seed.field (⨆ i, mZ.comap (z i)) P
  initial : ∀ᵐ ω ∂P, W 0 ω=x₀
  adapted : ∀ t≤n, Measurable[sampleHistory seed.field (fun i ↦ mZ.comap (z i)) t] (W t)
  steps : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ u : H, 2*η*(loss (W i.val ω) (z i ω)-loss u (z i ω)) ≤
    ‖(W i.val ω:E)-u‖^2-‖(W (i.val+1) ω:E)-u‖^2+η^2*(L (z i ω))^2

namespace Trajectory
variable {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : Fin n → Ω → Z}
variable (r : Trajectory P μ H loss L η n x₀ seed W z) (l : SampleObjective H μ loss L)

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
/-- Constrained sample models imply simultaneous comparisons at the realized slope. -/
theorem of_models (hη : 0<η) (hle : seed.field≤mΩ) (hm : ∀ i, Measurable (z i))
    (hind : iIndepFun z P) (hlaw : ∀ i,P.map (z i)=μ)
    (hseed : Indep seed.field (⨆ i,mZ.comap (z i)) P) (h₀ : ∀ᵐ ω ∂P,W 0 ω=x₀)
    (had : ∀ t≤n,Measurable[sampleHistory seed.field (fun i ↦ mZ.comap (z i)) t] (W t))
    (hmodel : ∀ᵐ ω ∂P, ∀ i : Fin n, ∃ model : E → ℝ,
      ProximalModelStep H η (L (z i ω)) (W i.val ω) (W (i.val+1) ω) model (fun v ↦ loss v (z i ω))) :
    Trajectory P μ H loss L η n x₀ seed W z := by
  refine ⟨hle,hm,hind,hlaw,hseed,h₀,had,?_⟩
  filter_upwards [hmodel] with ω hw
  intro i u
  obtain ⟨_,hs⟩ := hw i
  exact one_step hη hs u.2

abbrev history (_ : Trajectory P μ H loss L η n x₀ seed W z) (s : ℕ) :=
  sampleHistory seed.field (fun i ↦ mZ.comap (z i)) s
include r

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem hist_le (t : ℕ) : r.history t≤mΩ :=
  sampleHistory_le r.seed_le (fun i ↦ (r.observed i).comap_le) t

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem hist_mono {s t : ℕ} (hst : s≤t) : r.history s≤r.history t := by
  apply sup_le_sup_left
  apply iSup_mono
  intro i
  exact iSup_le fun h ↦ le_iSup_of_le (lt_of_lt_of_le h hst) le_rfl

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem meas {t : ℕ} (ht : t≤n) : Measurable (W t) := (r.adapted t ht).mono (r.hist_le t) le_rfl

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem fresh (i : Fin n) : Indep (r.history i.val) (mZ.comap (z i)) P :=
  sampleHistory_indep r.seed_le (fun j ↦ (r.observed j).comap_le) r.iid.iIndep r.seed_independent i

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem step_bound (_hη : 0<η) (i : Fin n) :
    ∀ᵐ ω ∂P, ∀ u : H, 2*η*(loss (W i.val ω) (z i ω)-loss u (z i ω)) ≤
      ‖(W i.val ω:E)-u‖^2-‖(W (i.val+1) ω:E)-u‖^2+η^2*(L (z i ω))^2 := by
  filter_upwards [r.steps] with ω hω
  exact hω i

include l
omit [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem move (hη : 0<η) (i : Fin n) :
    ∀ᵐ ω ∂P, ‖(W (i.val+1) ω:E)-W i.val ω‖≤η*L (z i ω) := by
  filter_upwards [r.step_bound hη i] with ω hω
  have h := hω (W i.val ω)
  simp only [sub_self,norm_zero,zero_pow (by decide : 2≠0),mul_zero,zero_sub] at h
  nlinarith only [h,mul_nonneg hη.le (l.nonneg (z i ω))]

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem sample_L2 (i : Fin n) : MemLp (fun ω ↦ L (z i ω)) 2 P :=
  l.second.comp_measurePreserving (show MeasurePreserving (z i) P μ from ⟨r.observed i,r.law i⟩)

omit [IsProbabilityMeasure μ] in
theorem state_L2 (hη : 0<η) : ∀ t≤n, MemLp (fun ω ↦ (W t ω:E)) 2 P := by
  intro t
  induction t with
  | zero =>
    intro _
    apply (memLp_const (μ := P) (p := 2) x₀.val).ae_eq
    filter_upwards [r.initial] with ω h
    exact congrArg Subtype.val h.symm
  | succ t ih =>
    intro ht
    let i : Fin n := ⟨t,by omega⟩
    have hi := ih (by omega)
    apply (hi.norm.add ((r.sample_L2 l i).const_mul η)).mono'
      (measurable_subtype_coe.comp (r.meas ht)).aestronglyMeasurable
    filter_upwards [r.move l hη i] with ω hw
    exact (norm_le_norm_add_norm_sub' (W (t+1) ω:E) (W t ω:E)).trans (add_le_add le_rfl hw)

end Trajectory
end LastIterate.Moments
