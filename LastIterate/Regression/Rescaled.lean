module
public import LastIterate.Regression.Experiment
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The alternative scalar upper-bound argument prior to squared-last
uses the implicit update as explicit SGD on a sample-dependent rescaling.
Only the loss, not its law or the feasible interval, is changed. -/
@[expose] public section
namespace LastIterate.Regression
open Set MeasureTheory
noncomputable def rescaled (η w : ℝ) (z : Obs) := loss w z/(1+η*(z.1:ℝ)^2)
theorem rescaled_deriv (η w : ℝ) (z : Obs) :
    HasDerivAt (fun v ↦ rescaled η v z) (slope w z/(1+η*(z.1:ℝ)^2)) w :=
  (deriv_loss w z).div_const _
theorem implicit_as_explicit {η : ℝ} (hη : 0<η) (w : State) (z : Obs) :
    step .implicit η w z = clip (w-η*(slope w z/(1+η*(z.1:ℝ)^2))) := by
  change clip _ = clip _
  congr 1; dsimp only [slope]
  field_simp [show 1+η*(z.1:ℝ)^2≠0 by positivity]; ring
theorem rescaled_regular {η : ℝ} (hη : 0<η) (z : Obs) :
    ConvexOn ℝ I (fun w ↦ rescaled η w z) ∧ LipschitzOnWith 2 (fun w ↦ rescaled η w z) I ∧
      ∀ w : State, loss w z-rescaled η w z∈Icc (0:ℝ) (2*η) := by
  let c := 1+η*(z.1:ℝ)^2
  have hd : 1≤c := by dsimp [c]; nlinarith only [mul_nonneg hη.le (sq_nonneg (z.1:ℝ))]
  have hp : 0<c := by linarith
  refine ⟨?_,?_,?_⟩
  · refine ⟨convex_Icc ..,?_⟩; intro x hx y hy s t hs ht he
    have h := (convex_loss z).2 hx hy hs ht he
    simp only [smul_eq_mul,rescaled]
    simpa only [smul_eq_mul,add_div,mul_div_assoc] using div_le_div_of_nonneg_right h hp.le
  · apply lipschitzOnWith_iff_dist_le_mul.mpr; intro x hx y hy
    rw [Real.dist_eq,rescaled,rescaled,←sub_div,abs_div,abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) hd).trans ((lipschitz_loss z).dist_le_mul x hx y hy)
  · intro w
    have hl := loss_range w z
    have hs : (z.1:ℝ)^2≤1 := by
      have h := sq_le_sq.mpr (show |(z.1:ℝ)|≤|1| by simpa using abs_le.mpr z.1.2)
      simpa using h
    have h₁ : loss w z*(η*(z.1:ℝ)^2)≤2*η :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hη.le) hl.1).trans (by nlinarith only [mul_le_mul_of_nonneg_right hl.2 hη.le])
    have h₂ : 0≤loss w z*(η*(z.1:ℝ)^2) := mul_nonneg hl.1 (mul_nonneg hη.le (sq_nonneg _))
    have he : loss w z-rescaled η w z=(loss w z*(η*(z.1:ℝ)^2))/c := by
      dsimp only [rescaled,c]; field_simp [hp.ne']; ring
    rw [he]; exact ⟨div_nonneg h₂ hp.le,(div_le_self h₂ hd).trans h₁⟩

theorem rescaled_excess (μ : Measure Obs) [IsProbabilityMeasure μ] {η : ℝ} (hη : 0<η) (w : State) :
    excessRisk I μ loss w≤excessRisk I μ (rescaled η) w+2*η := by
  have hj : Measurable (fun q : State × Obs ↦ rescaled η q.1 q.2) := by dsimp [rescaled,loss]; fun_prop
  have hi (v : State) : Integrable (rescaled η v) μ := by
    apply ((regular μ).integrable v).mono' (hj.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    apply Filter.Eventually.of_forall;intro z
    have h := (rescaled_regular hη z).2.2 v
    have hz : 0≤rescaled η v z := div_nonneg (loss_range v z).1 (by positivity)
    change ‖rescaled η v z‖ ≤ loss v z
    simpa only [Real.norm_eq_abs,abs_of_nonneg hz] using (sub_nonneg.mp h.1)
  have hh (v : State) : populationRisk μ loss v-populationRisk μ (rescaled η) v ∈ Icc (0:ℝ) (2*η) := by
    change (∫ z,loss v z ∂μ)-(∫ z,rescaled η v z ∂μ) ∈ _
    rw [←integral_sub ((regular μ).integrable v) (hi v)]
    exact ⟨integral_nonneg (fun z ↦ ((rescaled_regular hη z).2.2 v).1),
      (integral_mono (((regular μ).integrable v).sub (hi v)) (integrable_const _) (fun z ↦ ((rescaled_regular hη z).2.2 v).2)).trans_eq (by simp)⟩
  obtain ⟨p,hp⟩ := exists_min μ
  have hb : BddBelow (populationRisk μ (rescaled η) '' I) := by
    refine ⟨0,?_⟩; rintro _ ⟨v,hv,rfl⟩; apply integral_nonneg;intro z
    unfold rescaled; exact div_nonneg (loss_range ⟨v,hv⟩ z).1 (by positivity)
  have hopt := csInf_le hb (mem_image_of_mem (populationRisk μ (rescaled η)) p.2)
  rw [excessRisk,excessRisk,optimalRisk_eq_of_min p.2 hp]
  change sInf _ ≤ _ at hopt
  unfold optimalRisk; linarith only [hopt,(hh w).2,(hh p).1]

end LastIterate.Regression
