module
public import LastIterate.Panel.VectorExposure

/-! Bounded differences for the norm statistic, proved by integrating the
conditional moment generating functions along the product coordinates. -/
public section
namespace LastIterate.Panel.Exposure
open Set MeasureTheory ProbabilityTheory Real
variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Z) [IsProbabilityMeasure μ] {H : Z → E}

theorem mean_succ (h : Measurable H) (hb : ∀ z, ‖H z‖ ≤ 2) (v : E) (j : ℕ) :
    meanNorm μ H (j+1) v = ∫ t, meanNorm μ H j (v+H t) ∂μ :=
  split_test μ h hb v j continuous_id

/-- Varying the next coordinate moves its conditional expected terminal
norm in an interval of length four. Use scalar Hoeffding on precisely
this function of the exposed observation. -/
theorem exposure_increment (h : Measurable H) (hb : ∀ z, ‖H z‖ ≤ 2) (v : E) (j : ℕ) :
    HasSubgaussianMGF (fun t ↦ meanNorm μ H j (v+H t)-meanNorm μ H (j+1) v) 4 μ := by
  let c := meanNorm μ H j v
  have hl := meanNorm_lip μ h hb j
  have hn (z : Z) : |meanNorm μ H j (v+H z)-c|≤2 := by
    have hh := hl.dist_le_mul (v+H z) v
    simpa [c,Real.dist_eq,dist_eq_norm] using hh.trans (by simpa [dist_eq_norm] using hb z)
  have hh := hasSubgaussianMGF_of_mem_Icc
    ((hl.continuous.measurable.comp (measurable_const.add h)).aemeasurable (μ:=μ))
    (a:=c-2) (b:=c+2) (.of_forall (fun z ↦
      show meanNorm μ H j (v+H z)∈Icc (c-2) (c+2) from
        ⟨by linarith only [(abs_le.mp (hn z)).1],by linarith only [(abs_le.mp (hn z)).2]⟩))
  rw [mean_succ μ h hb]
  convert hh using 1
  · rfl
  · apply NNReal.eq
    push_cast
    norm_num [show c+2-(c-2)=4 by ring, Real.norm_eq_abs]

theorem norm_subgaussian (h : Measurable H) (hb : ∀ z, ‖H z‖ ≤ 2) (j : ℕ) (v : E) :
    HasSubgaussianMGF (fun z ↦ ‖endpoint H v z‖-meanNorm μ H j v) (4*j) (law μ j) := by
  induction j generalizing v with
  | zero =>
    constructor <;> intro t <;> simp [mgf,meanNorm,endpoint]
  | succ j ih =>
    constructor
    · intro t
      exact test_int (endpoint_meas h v _) (endpoint_bound hb v) (g:=fun s ↦ exp (t*(s-meanNorm μ H (j+1) v))) (by fun_prop)
    · intro t
      let A (s : Z) := exp (t*(meanNorm μ H j (v+H s)-meanNorm μ H (j+1) v))
      let b := exp (4*(j:ℝ)*t^2/2)
      let g (s : ℝ) := exp (t*(s-meanNorm μ H (j+1) v))
      have hg : Continuous g := by unfold g; fun_prop
      have h₁ := exposure_increment μ h hb v j
      have hint : Integrable A μ := h₁.integrable_exp_mul t
      have hp s : (∫ z, g ‖endpoint H (v+H s) z‖ ∂law μ j) ≤ A s*b := by
        have he : (fun z : Fin j → Z ↦ g ‖endpoint H (v+H s) z‖) =
            fun z ↦ A s * exp (t*(‖endpoint H (v+H s) z‖-meanNorm μ H j (v+H s))) := by
          funext z; unfold g A; rw [← exp_add]; congr 1; ring
        rw [he,integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        simpa [mgf,b] using (ih (v+H s)).mgf_le t
      have hi : Integrable (fun s ↦ ∫ z, g ‖endpoint H (v+H s) z‖ ∂law μ j) μ := by
        apply Integrable.integral_prod_left (f:=fun p : Z × (Fin j → Z) ↦ g ‖endpoint H (v+H p.1) p.2‖)
        apply test_int (R:=‖v‖+2+2*j) _ _ hg
        · exact (measurable_const.add (h.comp measurable_fst)).add
            (Finset.measurable_sum _ fun i _ ↦ h.comp ((measurable_pi_apply i).comp measurable_snd))
        · intro p; exact (endpoint_bound hb (v+H p.1) p.2).trans (by gcongr; exact (norm_add_le ..).trans (add_le_add le_rfl (hb _)))
      change (∫ z,g ‖endpoint H v z‖ ∂law μ (j+1)) ≤ _
      rw [split_test μ h hb v j hg]
      calc _ ≤ ∫ s, A s*b ∂μ := integral_mono hi (hint.mul_const b) hp
           _ ≤ exp (4*t^2/2)*b := by
             rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (h₁.mgf_le t) (exp_pos _).le
           _ = _ := by unfold b; rw [← exp_add]; congr 1; push_cast; ring

end LastIterate.Panel.Exposure
