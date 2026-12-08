module
public import LastIterate.Scalar.FiniteChain
public import LastIterate.Scalar.MomentLoss

/-! One-sided expected excess under the actual product law. The sample
descent is averaged using the fresh coordinate, before telescoping. -/
@[expose] public section
namespace LastIterate.Scalar
open Set MeasureTheory
variable {a b η : ℝ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : ℝ → Z → ℝ} {L : Z → ℝ}

def energy (p x : Ivl a b) : ℝ := ((x:ℝ)-p)^2
noncomputable def rightGap (μ : Measure Z) (loss : ℝ → Z → ℝ) (p x : Ivl a b) : ℝ :=
  populationRisk μ loss (max p x : Ivl a b)-populationRisk μ loss p

theorem compact_bound {S : Type*} [TopologicalSpace S] [CompactSpace S] {g : S → ℝ}
    (h : Continuous g) : ∃ C, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image h.norm.continuousOn
  exact ⟨C,fun x ↦ hC (mem_image_of_mem _ (mem_univ x))⟩

theorem test_int {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {ν : Measure A}
    [IsFiniteMeasure ν] {f : A → S} {g : S → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (hb : ∀ x, ‖g x‖≤C) : Integrable (fun q ↦ g (f q)) ν :=
  (integrable_const C).mono' (hg.comp hf).aestronglyMeasurable (.of_forall fun _ ↦ hb _)

theorem continuous_energy (p : Ivl a b) : Continuous (energy p) :=
  (continuous_subtype_val.sub continuous_const).pow 2

namespace MomentLoss
variable (l : MomentLoss a b μ loss L)
include l

theorem continuous_gap (p : Ivl a b) : Continuous (rightGap μ loss p) :=
  (l.risk_lipschitz.continuous.comp (continuous_const.max continuous_id)).sub continuous_const

theorem monotone_gap {p : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p) :
    Monotone (rightGap μ loss p) :=
  fun _ _ h ↦ sub_le_sub_right (l.risk_monotone_above hp (le_max_left ..) (max_le_max_left _ h)) _

theorem mean_step (hη : 0<η) (p x : Ivl a b) (hx : p≤x) :
    2*η*rightGap μ loss p x ≤ energy p x -
      (∫ z, energy p (l.map η p x z) ∂μ) + 5*η^2*(∫ z,L z^2 ∂μ) := by
  obtain ⟨C,hC⟩ := compact_bound (continuous_energy p)
  have hi := test_int (ν:=μ) ((l.map_measurable η p).comp (measurable_const (a:=x) |>.prodMk measurable_id))
    (continuous_energy p).measurable hC
  have hd := (l.integrable x).sub (l.integrable p)
  change Integrable (fun z ↦ energy p (l.map η p x z)) μ at hi
  have hdiff : Integrable (fun z ↦ energy p x-energy p (l.map η p x z)) μ :=
    (integrable_const _).sub hi
  have h := integral_mono ((hd.const_mul (2*η))) (((integrable_const (energy p x)).sub hi).add
    (l.integral_sq.const_mul (5*η^2))) (fun z ↦ by
      change 2*η*(loss x z-loss p z) ≤ energy p x-energy p (l.map η p x z)+5*η^2*L z^2
      simpa only [energy,mul_pow,mul_assoc] using l.map_descent hη p x z)
  change (∫ z,2*η*(loss x z-loss p z) ∂μ) ≤
    ∫ z,energy p x-energy p (l.map η p x z)+5*η^2*L z^2 ∂μ at h
  rw [integral_const_mul,integral_sub (l.integrable x) (l.integrable p),
    integral_add hdiff (l.integral_sq.const_mul (5*η^2)),
    integral_sub (integrable_const (energy p x)) hi,integral_const_mul] at h
  simpa only [rightGap,max_eq_right hx,populationRisk,integral_const,probReal_univ,one_smul] using h

theorem mean_drift (hη : 0<η) (p top : Ivl a b) (hpt : p≤top) (n : ℕ) :
    2*η*Chain.mean μ (l.map η p) (rightGap μ loss p) n top ≤
    Chain.mean μ (l.map η p) (energy p) n top -
    Chain.mean μ (l.map η p) (energy p) (n+1) top + 5*η^2*(∫ z,L z^2 ∂μ) := by
  let T := l.map η p
  let X := Chain.run T n top
  have ht := l.map_measurable η p
  have hx : Measurable X := (Chain.run_meas ht n).comp (measurable_const.prodMk measurable_id)
  obtain ⟨C,hC⟩ := compact_bound (continuous_energy p)
  obtain ⟨D,hD⟩ := compact_bound (l.continuous_gap p)
  have hG := test_int (ν:=Chain.law μ n) hx (l.continuous_gap p).measurable hD
  have hV := test_int (ν:=Chain.law μ n) hx (continuous_energy p).measurable hC
  have hW : Integrable (fun q : (Fin n → Z) × Z ↦ energy p (T (X q.1) q.2)) ((Chain.law μ n).prod μ) :=
    test_int (ht.comp ((hx.comp measurable_fst).prodMk measurable_snd)) (continuous_energy p).measurable hC
  have hN := hW.integral_prod_left
  change Integrable (fun z ↦ ∫ t,energy p (T (X z) t) ∂μ) (Chain.law μ n) at hN
  have hdiff : Integrable (fun z ↦ energy p (X z)-(∫ t,energy p (T (X z) t) ∂μ)) (Chain.law μ n) :=
    hV.sub hN
  let c := 5*η^2*(∫ z,L z^2 ∂μ)
  have h := integral_mono (hG.const_mul (2*η)) ((hV.sub hN).add (integrable_const c))
    (fun z ↦ l.mean_step hη p (X z) (Chain.run_floor hpt (l.floor_le η p) n z))
  change (∫ z,2*η*rightGap μ loss p (X z) ∂Chain.law μ n) ≤
    ∫ z,energy p (X z)-(∫ t,energy p (T (X z) t) ∂μ)+c ∂Chain.law μ n at h
  rw [integral_const_mul,integral_add hdiff (integrable_const c),integral_sub hV hN] at h
  rw [Chain.mean_last μ (continuous_energy p).measurable hC ht n top]
  simpa only [Chain.mean,integral_const,probReal_univ,one_smul] using h

theorem upper_mean (hη : 0<η) {p : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    {top : Ivl a b} (htop : ∀ x, x≤top) {n : ℕ} (hn : 0<n) :
    Chain.mean μ (l.map η p) (rightGap μ loss p) n top ≤
      energy p top/(2*n*η) + (5/2)*η*(∫ z,L z^2 ∂μ) := by
  let A (j : ℕ) := Chain.mean μ (l.map η p) (rightGap μ loss p) j top
  let V (j : ℕ) := Chain.mean μ (l.map η p) (energy p) j top
  let c := 5*η^2*(∫ z,L z^2 ∂μ)
  obtain ⟨D,hD⟩ := compact_bound (l.continuous_gap p)
  have ha : Antitone A := Chain.mean_antitone μ (l.monotone_gap hp) (l.continuous_gap p).measurable hD
    (l.map_measurable η p) (l.map_monotone η p) htop
  have hb (j : ℕ) (hj : j≤n) : 2*η*j*A n ≤ V 0-V j+j*c := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := l.mean_drift hη p top (htop p) j
      change 2*η*A j ≤ V j-V (j+1)+c at h
      have hle := ha (Nat.le_of_succ_le hj)
      have hi := ih (Nat.le_of_succ_le hj)
      push_cast
      nlinarith only [h,hi,mul_le_mul_of_nonneg_left hle (by positivity : 0≤2*η)]
  have hv : 0≤V n := integral_nonneg fun _ ↦ sq_nonneg _
  have h := hb n le_rfl
  change 2*η*n*A n ≤ Chain.mean μ (l.map η p) (energy p) 0 top-V n+n*c at h
  rw [Chain.mean_zero] at h
  change A n ≤ _
  have hd : 0<2*(n:ℝ)*η := by positivity
  rw [← sub_le_iff_le_add,le_div_iff₀ hd]
  dsimp [c] at h
  nlinarith only [h,hv]

end MomentLoss
end LastIterate.Scalar
