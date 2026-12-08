module

public import LastIterate.Schedules.Walk
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import all LastIterate.Schedules.Walk
import all LastIterate.Lower.AffineTesting

/-! The same uniform variable couples each fair/biased coordinate (4239–4249).
Bounding an expected absolute displacement permits arbitrary fixed starting
positions, including the state after conditioning on a prescribed seed. -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory AffineTesting Signs
open scoped BigOperators ENNReal

noncomputable abbrev uniform : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure uniform := ⟨by simp [uniform,Real.volume_Ioc]⟩
def fair : Bias := ⟨0,by norm_num,by norm_num⟩
noncomputable def cut (r : Bias) := (1-r.val)/2
theorem cut_mem (r : Bias) : cut r ∈ Icc 0 1 := by constructor <;> dsimp [cut] <;> linarith [r.2.1,r.2.2]
noncomputable def draw (r : Bias) (u : ℝ) : Bool := if u≤cut r then true else false
theorem draw_meas (r : Bias) : Measurable (draw r) := Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem uniform_segment {a b : ℝ} (ha : 0≤a) (hb : b≤1) (hab : a≤b) :
    uniform.real (Ioc a b) = b-a := by
  rw [measureReal_def,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb),Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem draw_law (r : Bias) : MeasurePreserving (draw r) uniform (signLaw r) := by
  refine ⟨draw_meas r, Measure.ext_of_singleton fun b ↦ ?_⟩
  have htrue : (draw r) ⁻¹' {true} = Iic (cut r) := by ext x; simp [draw]
  have hfalse : (draw r) ⁻¹' {false} = (Iic (cut r))ᶜ := by ext x; simp [draw]
  have hc : uniform.real (Iic (cut r)) = cut r := by
    rw [measureReal_def,Measure.restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,min_eq_right (cut_mem r).2,
      Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (cut_mem r).1]
  rw [Measure.map_apply (draw_meas r) (measurableSet_singleton _)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change uniform.real _ = (signLaw r).real _
  rw [signLaw,law_atom]
  cases b
  · rw [hfalse,probReal_compl_eq_one_sub measurableSet_Iic,hc]; simp [weight,AffineTesting.flip,cut]; ring
  · rw [htrue,hc]; simp [weight,AffineTesting.flip,cut,sub_eq_add_neg]

theorem draws_differ (r q : Bias) : uniform.real {u | draw r u ≠ draw q u} = |r.val-q.val|/2 := by
  have hineq (a b : Bias) (hh : cut a ≤ cut b) : {u | draw a u ≠ draw b u} = Ioc (cut a) (cut b) := by
    ext u
    by_cases ha : u ≤ cut a
    · simp [draw,ha,ha.trans hh,not_lt.mpr ha]
    · simp [draw,ha,lt_of_not_ge ha]
  rcases le_total (cut r) (cut q) with h|h
  · rw [hineq r q h,uniform_segment (cut_mem r).1 (cut_mem q).2 h]
    dsimp [cut] at h ⊢
    rw [abs_of_nonneg (by linarith : 0≤r.val-q.val)]; ring
  · rw [show {u | draw r u ≠ draw q u} = {u | draw q u ≠ draw r u} from by ext u; simp [ne_comm],
      hineq q r h,uniform_segment (cut_mem q).1 (cut_mem r).2 h]
    dsimp [cut] at h ⊢
    rw [abs_of_nonpos (by linarith : r.val-q.val≤0)]; ring

theorem draw_mono {r q : Bias} (h : r.val≤q.val) (u : ℝ) : sign (draw q u) ≤ sign (draw r u) := by
  have hc : cut q ≤ cut r := by dsimp [cut]; linarith
  by_cases hq : u≤cut q
  · simp [draw,hq,hq.trans hc]
  · by_cases hr : u≤cut r <;> simp [draw,hq,hr,sign]

noncomputable abbrev cube (n : ℕ) := Measure.pi (fun _ : Fin n ↦ uniform)
noncomputable abbrev productLaw {n : ℕ} (r : Fin n → Bias) := Measure.pi (fun i ↦ signLaw (r i))
noncomputable abbrev signs {n : ℕ} (r : Fin n → Bias) (u : Fin n → ℝ) (i : Fin n) := draw (r i) (u i)
theorem signs_map {n : ℕ} (r : Fin n → Bias) :
    MeasurePreserving (signs r) (cube n) (productLaw r) := measurePreserving_pi _ _ (fun i ↦ draw_law (r i))

def readSign {n : ℕ} (z : Fin n → Bool) (i : ℕ) := if hi : i<n then z ⟨i,hi⟩ else false
noncomputable abbrev terminal {n : ℕ} (x : ℝ) (γ : ℕ → ℝ) (z : Fin n → Bool) := walk 1 x γ (readSign z) n

theorem uniform_coupling {n : ℕ} (r q : Fin n → Bias) (x : ℝ) (hx : x∈Icc (0:ℝ) 1)
    (γ : ℕ → ℝ) (hγ : ∀ i, 0≤γ i) :
    (∫ u, |terminal x γ (signs r u)-terminal x γ (signs q u)| ∂cube n) ≤ ∑ i, γ i.val*|((r i).val-(q i).val)| := by
  classical
  let bad (i : Fin n) := {u : Fin n → ℝ | signs r u i ≠ signs q u i}
  have hm (i : Fin n) : MeasurableSet (bad i) := (measurableSet_eq_fun
    ((draw_meas _).comp (measurable_pi_apply i)) ((draw_meas _).comp (measurable_pi_apply i))).compl
  have hp (i : Fin n) : (cube n).real (bad i) = |(r i).val-(q i).val|/2 := by
    have he := measurePreserving_eval (fun _ : Fin n ↦ uniform) i
    change (cube n).real ((fun u ↦ u i) ⁻¹' {v | draw (r i) v ≠ draw (q i) v}) = _
    have hh : MeasurableSet {v | draw (r i) v ≠ draw (q i) v} := (measurableSet_eq_fun (draw_meas _) (draw_meas _)).compl
    rw [measureReal_def,← Measure.map_apply (μ:=cube n) he.measurable hh,he.map_eq]
    exact draws_differ _ _
  let f (i : Fin n) := (bad i).indicator (fun _ ↦ 2*γ i.val)
  have hi (i : Fin n) : Integrable (f i) (cube n) := (integrable_const _).indicator (hm i)
  have hmeas (v : Fin n → Bias) : Measurable (fun u ↦ terminal x γ (signs v u)) :=
    (measurable_of_finite (terminal (n:=n) x γ)).comp (signs_map v).measurable
  have hab : Integrable (fun u ↦ |terminal x γ (signs r u)-terminal x γ (signs q u)|) (cube n) := by
    apply (integrable_const (1:ℝ)).mono' (continuous_abs.measurable.comp ((hmeas r).sub (hmeas q))).aestronglyMeasurable
    apply ae_of_all
    intro u
    obtain ⟨h₁,h₂⟩ := walk_mem hx γ (readSign (signs r u)) n
    obtain ⟨h₃,h₄⟩ := walk_mem hx γ (readSign (signs q u)) n
    change ‖|walk 1 x γ (readSign (signs r u)) n-walk 1 x γ (readSign (signs q u)) n|‖ ≤ 1
    simp only [Real.norm_eq_abs,abs_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have bound (u) : |terminal x γ (signs r u)-terminal x γ (signs q u)| ≤ ∑ i, f i u := by
    have hh := walk_coupling (D:=1) (x:=x) hγ (readSign (signs r u)) (readSign (signs q u)) n
    rw [← Fin.sum_univ_eq_sum_range] at hh
    apply hh.trans_eq
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : signs r u i = signs q u i <;> simp [f,bad,readSign,h]
  have ht := integral_mono hab (integrable_finsetSum Finset.univ fun i _ ↦ hi i) bound
  rw [integral_finsetSum _ fun i _ ↦ hi i] at ht
  apply ht.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  rw [integral_indicator_const _ (hm i),hp,smul_eq_mul]; ring

end LastIterate.Schedules
