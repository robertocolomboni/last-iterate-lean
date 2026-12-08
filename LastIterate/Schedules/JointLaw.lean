module
public import LastIterate.Schedules.Seed
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import all LastIterate.Schedules.Auxiliary
import all LastIterate.Schedules.Selection
/-! The selected block defines a genuinely measurable Markov kernel. Its
composition product changes only the signs and keeps the seed marginal. -/
public section
namespace LastIterate.Schedules
open MeasureTheory ProbabilityTheory AffineTesting Set
open scoped ProbabilityTheory BigOperators
variable {U : Type*} [MeasurableSpace U] {n : ℕ}
abbrev Mask (n : ℕ) := Fin n → Bool
noncomputable abbrev masked (r : Bias) (k : Mask n) (i : Fin n) := if k i then AffineTesting.flip r else r
noncomputable abbrev maskLaw (r : Bias) (k : Mask n) := productLaw (masked r k)
noncomputable def maskKernel (r : Bias) (k : U → Mask n) (hk : Measurable k) : Kernel U (Fin n → Bool) :=
  ⟨fun u ↦ maskLaw r (k u),(measurable_of_finite (maskLaw r)).comp hk⟩
instance (r : Bias) (k : U → Mask n) (hk : Measurable k) : IsMarkovKernel (maskKernel r k hk) where
  isProbabilityMeasure u := inferInstanceAs (IsProbabilityMeasure (maskLaw r (k u)))
noncomputable abbrev maskedJoint (ν : Measure U) (r : Bias) (k : U → Mask n) (hk : Measurable k) :=
  ν ⊗ₘ maskKernel r k hk

theorem masked_seed_marginal (ν : Measure U) [IsProbabilityMeasure ν] (r : Bias)
    (k : U → Mask n) (hk : Measurable k) :
    (maskedJoint ν r k hk).map Prod.fst = ν := by
  ext T hT
  rw [Measure.map_apply measurable_fst hT,show Prod.fst ⁻¹' T = T ×ˢ (univ : Set (Fin n → Bool)) by ext; simp,
    Measure.compProd_apply_prod hT MeasurableSet.univ]
  simp

noncomputable abbrev maskCount (k : Mask n) : ℝ := ∑ i,if k i then (1:ℝ) else 0
namespace Prescription
variable (p : Prescription U)
noncomputable def selected (n : ℕ) (s r : ℝ) (hr : 0<r) (u : U) (i : Fin n) : Bool := by
  classical
  exact decide (u ∈ active p.γ n s ∧ i.val ∈ block (p.γ u) n r hr)
theorem selected_meas (n : ℕ) (s r : ℝ) (hr : 0<r) : Measurable (p.selected n s r hr) := by
  classical
  apply Measurable.of_eval
  intro i
  have hleft := firstBelow_meas p.γ p.γ_meas n (6/r) (by positivity)
  have hright := firstBelow_meas p.γ p.γ_meas n (1/(16*r)) (by positivity)
  have h : MeasurableSet {u | u ∈ active p.γ n s ∧ ↑i ∈ block (p.γ u) n r hr} := by
    simp only [block,Finset.mem_Ico]
    exact (p.active_meas n s).inter ((measurableSet_le hleft (measurable_const (a:=i.val))).inter
      (measurableSet_lt (measurable_const (a:=i.val)) hright))
  have he : (fun u ↦ p.selected n s r hr u i) =
      fun u ↦ if u ∈ {v | v ∈ active p.γ n s ∧ i.val ∈ block (p.γ v) n r hr} then true else false := by
    funext u; simp [selected]
  rw [he]
  exact measurable_const.ite h measurable_const

theorem selected_count (n : ℕ) (s r : ℝ) (hr : 0<r) (u : U) :
    maskCount (p.selected n s r hr u) = blockLength p.γ n s r hr u := by
  classical
  by_cases he : u∈active p.γ n s
  · simp only [maskCount,selected,decide_eq_true_eq,he,true_and,blockLength,↓reduceIte]
    let B := block (p.γ u) n r hr
    change (∑ i : Fin n, if i.val ∈ B then (1:ℝ) else 0) = B.card
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i ∈ B then (1:ℝ) else 0), ← Finset.sum_filter]
    have hh : (Finset.range n).filter (·∈B) = B := by
      ext i; simp only [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
      exact fun hi ↦ (Finset.mem_Ico.mp hi).2.trans_le (below_le (p.γ u) n _ _)
    simp [hh]
  · simp [maskCount,selected,he,blockLength]

noncomputable abbrev auxJoint (ν : Measure U) (n : ℕ) (s : ℝ) (r : Bias) (hr : 0<r.val) :=
  maskedJoint ν r (p.selected n s r.val hr) (p.selected_meas n s r.val hr)
noncomputable abbrev upperEvent (n : ℕ) := {y : U × (Fin n → Bool) | 1/4 ≤ p.output n y}
theorem upperEvent_meas (n : ℕ) : MeasurableSet (p.upperEvent n) := measurableSet_le measurable_const (p.output_meas n)
theorem aux_event (ν : Measure U) [IsProbabilityMeasure ν] (n : ℕ) (s : ℝ) (r : Bias)
    (hr : 0<r.val) (hr' : r.val≤1/4) (hs : 6/r.val<s) (hE : 1/2 ≤ ν.real (active p.γ n s)) :
    1/128 ≤ (p.auxJoint ν n s r hr).real (p.upperEvent n) := by
  classical
  let k := p.selected n s r.val hr
  let K := maskKernel r k (p.selected_meas n s r.val hr)
  let A := p.upperEvent n
  let E := active p.γ n s
  let π (u : U) := (K u).real (Prod.mk u ⁻¹' A)
  have hπ : Measurable π := (Kernel.measurable_kernel_prodMk_left (κ:=K) (p.upperEvent_meas n)).ennreal_toReal
  have hi : Integrable π ν := unit_integrable hπ (fun _ ↦ ⟨measureReal_nonneg,
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩)
  have hl (u : U) : E.indicator (fun _ ↦ (1/64:ℝ)) u ≤ π u := by
    by_cases hu : u∈E
    · rw [indicator_of_mem hu]
      have hb := block_bounds (p.γ u) (fun i ↦ (p.γ_mem u i).2) hr hr' (hs.trans_le hu)
      change 1/64 ≤ (productLaw (masked r (k u))).real {z | 1/4 ≤ terminal (p.x u) (p.γ u) z}
      have hm : masked r (k u) = fun i ↦ blockBias r (left (p.γ u) n r.val hr) (right (p.γ u) n r.val hr) i.val := by
        funext i; simp only [masked,k,selected,show u ∈ active p.γ n s from hu,true_and,decide_eq_true_eq,block,Finset.mem_Ico,blockBias]
      rw [hm]; exact conditional_aux r hr.le hb.1 hb.2.1 _ (p.x_mem _) _ (fun i ↦ (p.γ_mem _ i).1) hb.2.2.1 hb.2.2.2
    · rw [indicator_of_notMem hu]; exact measureReal_nonneg
  have hh := integral_mono ((integrable_const _).indicator (p.active_meas n s)) hi hl
  rw [integral_indicator_const _ (p.active_meas n s),smul_eq_mul] at hh
  change _ ≤ ((ν ⊗ₘ K) A).toReal
  rw [Measure.compProd_apply (p.upperEvent_meas n),← integral_toReal
    (Kernel.measurable_kernel_prodMk_left (κ:=K) (p.upperEvent_meas n)).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  exact (by linarith only [hE] : 1/128 ≤ ν.real E*(1/64:ℝ)).trans hh
end Prescription
end LastIterate.Schedules
