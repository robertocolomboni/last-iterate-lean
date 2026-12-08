module
public import LastIterate.Schedules.Horizons
import all LastIterate.Schedules.Walk
import all LastIterate.Schedules.Seed
import all LastIterate.Schedules.Coupling
import all LastIterate.Lower.SmallStep
/-! Dimensionful sample-independent schedules, arbitrary affine-update rules,
and conversion to the paper's genuine upper quantile, not a change from
the closed lower-tail event Δ≥a to the strict event Δ>a. -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory AffineTesting
open scoped NNReal
variable {U : Type*} [MeasurableSpace U] {n : ℕ} {D G : ℝ}

structure Schedule (U : Type*) [MeasurableSpace U] (n : ℕ) (D : ℝ) where
  start : U → Icc 0 D
  η : U → Fin n → ℝ≥0
  start_meas : Measurable start
  step_meas : ∀ i, Measurable (fun u ↦ η u i)

abbrev Inputs (D : ℝ) (n : ℕ) := Icc 0 D × (Fin n → ℝ≥0)
/-- In particular *any* joint distribution on all the prescribed inputs is
admitted; no independence between start and step coordinates is imposed. -/
def inputs (D : ℝ) (n : ℕ) : Schedule (Inputs D n) n D where
  start := Prod.fst
  η := Prod.snd
  start_meas := measurable_fst
  step_meas i := (measurable_pi_apply i).comp measurable_snd

namespace Schedule
variable (a : Schedule U n D)
noncomputable abbrev step (u : U) (i : ℕ) : ℝ := if hi : i<n then (a.η u ⟨i,hi⟩ : ℝ) else 0
theorem step_nonneg (u : U) (i : ℕ) : 0≤a.step u i := by unfold step; split <;> positivity
noncomputable def normalized (G : ℝ) (hD : 0<D) (hG : 0≤G) : Prescription U where
  x u := (a.start u).val/D
  γ u i := min (G*a.step u i/D) 1
  x_meas := (measurable_subtype_coe.comp a.start_meas).div_const _
  γ_meas i := by
    have h : Measurable (fun u ↦ a.step u i) := by
      by_cases hi : i<n
      · simp only [step,hi,↓reduceDIte]
        exact NNReal.continuous_coe.measurable.comp (a.step_meas ⟨i,hi⟩)
      · simp [step,hi]
    exact ((h.const_mul _).div_const _).min measurable_const
  x_mem u := ⟨div_nonneg (a.start u).2.1 hD.le,(div_le_one hD).mpr (a.start u).2.2⟩
  γ_mem u i := ⟨le_min (div_nonneg (mul_nonneg hG (a.step_nonneg u i)) hD.le) zero_le_one,min_le_right ..⟩

noncomputable abbrev path (G : ℝ) (t : ℕ) (y : U × (Fin n → Bool)) :=
  walk D (a.start y.1).val (fun i ↦ G*a.step y.1 i) (readSign y.2) t
theorem scale_path (hD : 0<D) (hG : 0≤G) (y : U × (Fin n → Bool)) :
    a.path G n y = D*(a.normalized G hD hG).output n y :=
  walk_scale hD hG (a.start y.1).2 _ (a.step_nonneg y.1) _ _

/-- The rule is common across laws. Only its behavior on the two affine
slopes of this single loss is restricted. Null sets may vary by true law. -/
structure Rule (ν : Measure U) (G : ℝ) where
  W : ℕ → U × (Fin n → Bool) → ℝ
  terminal_meas : Measurable (W n)
  initial : ∀ q : Bias, ∀ᵐ y ∂ν.prod (iid q n), W 0 y = (a.start y.1).val
  update : ∀ q : Bias, ∀ᵐ y ∂ν.prod (iid q n), ∀ i : Fin n,
    W (i.val+1) y = clip D (W i.val y - (a.η y.1 i:ℝ)*(-G*Signs.sign (y.2 i)))

namespace Rule
variable {a} {ν : Measure U} (R : a.Rule ν G)
theorem agrees (q : Bias) : ∀ᵐ y ∂ν.prod (iid q n), ∀ t≤n, R.W t y = a.path G t y := by
  filter_upwards [R.initial q,R.update q] with y hi hu
  intro t
  induction t with
  | zero => exact fun _ ↦ hi
  | succ i ih =>
    intro ht
    have hi : i<n := by omega
    rw [hu ⟨i,hi⟩,ih hi.le]
    change clip D (a.path G i y - _*_) = clip D (a.path G i y + G*a.step y.1 i*Signs.sign (readSign y.2 i))
    simp only [step,readSign,hi,↓reduceDIte]
    congr 1; ring

noncomputable abbrev gap (q : Bias) (y : U × (Fin n → Bool)) :=
  excessRisk (Icc 0 D) (signLaw q) (sampleLoss G) (R.W n y)

theorem gap_scaled (q : Bias) (hD : 0<D) (hG : 0≤G) :
    ∀ᵐ y ∂ν.prod (iid q n), R.gap q y = D*G*
      excessRisk (Icc 0 1) (signLaw q) (sampleLoss 1) ((a.normalized G hD hG).output n y) := by
  filter_upwards [R.agrees q] with y hy
  rw [gap,hy n le_rfl,a.scale_path hD hG,excess_eq hD.le hG,excess_eq zero_le_one zero_le_one]
  split <;> ring
theorem gap_meas (q : Bias) (hD : 0≤D) (hG : 0≤G) : Measurable (R.gap q) := by
  have hh (y) := excess_eq hD hG q (R.W n y)
  change Measurable (fun y ↦ excessRisk _ _ _ (R.W n y))
  simp_rw [hh]
  split
  · exact R.terminal_meas.const_mul _
  · exact (measurable_const.sub R.terminal_meas).const_mul _
theorem gap_bounded (q : Bias) (hD : 0<D) (hG : 0≤G) :
    ∀ᵐ y ∂ν.prod (iid q n), R.gap q y ≤ D*G := by
  filter_upwards [R.gap_scaled q hD hG] with y hy
  rw [hy,excess_eq zero_le_one zero_le_one]
  calc _ ≤ D*G*1 := mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD.le hG)
       _ = _ := mul_one _
  have hw := (a.normalized G hD hG).output_mem y
  split
  · simp only [one_mul]; exact (mul_le_mul_of_nonneg_right q.2.2 hw.1).trans (by simpa using hw.2)
  · simp only [one_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith [q.2.1] : -q.val≤1) (sub_nonneg.mpr hw.2)).trans (by linarith [hw.1])
end Rule
end Schedule

theorem quantile_of_closed_tail {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {f : X → ℝ} (hf : Measurable f) {B t δ : ℝ} (hB : 0≤B) (hb : ∀ᵐ x ∂P,f x≤B)
    (hδ : 0≤δ) (h : δ<P.real {x | t≤f x}) : t ≤ SmallStep.upperQuantile P f δ := by
  apply le_csInf
  · refine ⟨B,hB,?_⟩
    have hh : {x | f x≤B} =ᵐ[P] univ := by filter_upwards [hb] with x hx; simp [hx]
    rw [measureReal_congr hh,probReal_univ]; linarith
  · intro v hv
    by_contra! hh
    have hs : {x | t≤f x} ⊆ {x | f x≤v}ᶜ := fun _ hx hv' ↦ (not_le.mpr hh) (hx.trans hv')
    have hp := measureReal_mono (μ:=P) hs
    rw [probReal_compl_eq_one_sub (measurableSet_le hf measurable_const)] at hp
    linarith only [h,hp,hv.2]

theorem Rule_transfer {a : Schedule U n D} {ν : Measure U} [IsProbabilityMeasure ν] (R : a.Rule ν G)
    (hD : 0<D) (hG : 0<G) (q : Bias) {t δ : ℝ} (hδ : 0≤δ)
    (h : δ < (ν.prod (iid q n)).real {y | t ≤ excessRisk (Icc 0 1) (signLaw q) (sampleLoss 1) ((a.normalized G hD hG.le).output n y)}) :
    δ < (ν.prod (iid q n)).real {y | D*G*t ≤ R.gap q y} ∧
    D*G*t ≤ SmallStep.upperQuantile (ν.prod (iid q n)) (R.gap q) δ := by
  have hp : δ<(ν.prod (iid q n)).real {y | D*G*t ≤ R.gap q y} := by
    apply h.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [R.gap_scaled q hD hG.le] with y hy
    intro hh; exact hy ▸ mul_le_mul_of_nonneg_left hh (mul_nonneg hD.le hG.le)
  exact ⟨hp,quantile_of_closed_tail _ (R.gap_meas _ hD.le hG.le) (mul_nonneg hD.le hG.le)
    (R.gap_bounded _ hD hG.le) hδ hp⟩
end LastIterate.Schedules
