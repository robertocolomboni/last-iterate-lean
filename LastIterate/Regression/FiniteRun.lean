module
public import LastIterate.Regression.Experiment
public import LastIterate.Normalization.Isometric
public import LastIterate.Main

/-! Realize both methods as finite adapted learners in exactly the
statistical contract of the main bound. Out-of-horizon indices are padding. -/
@[expose] public section
namespace LastIterate.Regression
open Set MeasureTheory ProbabilityTheory Scalar Coordinates

noncomputable def data (n t : ℕ) (z : Fin n → Obs) : Obs := if h : t<n then z ⟨t,h⟩ else (zero,zero)
theorem data_eq {n : ℕ} (i : Fin n) : data n i.val = fun z ↦ z i := by
  funext z; simp [data,i.isLt]
noncomputable def path (m : Method) (η : ℝ) (n : ℕ) : ℕ → (Fin n → Obs) → State
  | 0,_ => start
  | k+1,z => step m η (path m η n k z) (data n k z)
theorem path_chain (m : Method) (η : ℝ) {n t : ℕ} (ht : t≤n) (z : Fin n → Obs) :
    path m η n t z = Chain.run (step m η) t start (fun i ↦ z (i.castLE ht)) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [path,ih (by omega),Chain.run,data,dite_eq_left (by omega)]
    rfl
theorem fit (m : Method) {η : ℝ} (hη : 0<η) (n : ℕ) (μ : Measure Obs) [IsProbabilityMeasure μ] :
    FiniteSampleRun (Chain.law μ n) μ I loss η 2 n start ⟨⊥⟩ (path m η n) (data n) := by
  have hm (i : Fin n) : Measurable (data n i.val) := by rw [data_eq];exact measurable_pi_apply i
  refine ⟨bot_le,hm,?_,?_,indep_bot_left _,.of_forall fun _ ↦ rfl,?_,?_⟩
  · simp_rw [data_eq];exact iIndepFun_pi (X:=fun _ : Fin n ↦ id) (μ:=fun _ ↦ μ) (fun _ ↦ aemeasurable_id)
  · intro i; rw [data_eq]; exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
  · intro t ht; let hist := sampleHistory (⊥ : MeasurableSpace (Fin n → Obs))
      (fun i : Fin n ↦ (inferInstance : MeasurableSpace Obs).comap (data n i.val)) t
    have hpre (i : Fin t) : Measurable[hist] (fun z : Fin n → Obs ↦ z (i.castLE ht)) := by
      rw [←data_eq (i.castLE ht)]
      apply measurable_iff_comap_le.mpr
      exact le_sup_of_le_right (le_iSup_of_le (i.castLE ht) (le_iSup_of_le i.isLt le_rfl))
    have hc : Measurable[hist] (fun _ : Fin n → Obs ↦ start) := measurable_const
    have h := (Chain.run_meas (measurable_step m η) t).comp
      (hc.prodMk (Measurable.of_eval hpre))
    rw [funext (path_chain m η ht)]
    exact h
  · apply Filter.Eventually.of_forall; intro ω i hi v hv
    exact one_step hη (model_step m hη (path m η n i ω) (data n i ω)) hv
theorem population_loss (μ : Measure Obs) [IsProbabilityMeasure μ] : PopulationLossOn I μ loss 2 := by
  refine ⟨(regular μ).joint,convex_loss,?_,(regular μ).anchor⟩
  intro x hx y hy z
  simpa [Real.dist_eq,Real.norm_eq_abs] using (lipschitz_loss z).dist_le_mul x hx y hy

/-- The precise main expectation used by the paper. The diameter 2 gives
initial distance D=2, and the actual squared loss has G=2. -/
theorem upper_raw :
    ∃ C : ℝ, 0<C ∧ ∀ (m : Method) (η : ℝ),0<η → ∀ n : ℕ,0<n →
    worst m η n ≤ C*(1/(n*η)+η) := by
  obtain ⟨C,hC,h⟩ := last_iterate_expected.{0,0}
  refine ⟨4*C,by positivity,?_⟩; intro m η hη n hn
  let : Nonempty (ProbabilityMeasure Obs) := ⟨⟨Measure.dirac (zero,zero),inferInstance⟩⟩
  apply ciSup_le; intro μ
  have hd : ∀ x∈I,∀ y∈I,‖x-y‖≤2 := fun _ hx _ hy ↦ by
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  let e := Coordinates.scalar
  have hl := population e (population_loss μ)
  have hc := closed e (show IsClosed I from isClosed_Icc)
  have hb : Bornology.IsBounded (domain e I) := Metric.isBounded_iff.mpr ⟨2,by
    intro x hx y hy;simpa only [dist_eq_norm] using diameter e hd x hx y hy⟩
  obtain ⟨u,hu,hm⟩ := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc,hb⟩).exists_isMinOn
    ⟨point e start,(point e start).2⟩ (hl.lipschitzOnWith (by norm_num)).continuousOn
  have hdist := Metric.infDist_le_dist_of_mem (x:=(point e start).val)
    (show u∈riskMinimizers _ _ _ from ⟨hu,(optimalRisk_eq_of_min hu hm).symm⟩)
  rw [dist_eq_norm] at hdist
  have hr := h (Coordinates.run e (fit m hη n μ)) hl hη (by norm_num) (convex e (convex_Icc ..)) hc
    ⟨u,hu,hm⟩ (hdist.trans (diameter e hd _ (point e start).2 u hu)) (by decide) hn
  simp only [Function.comp_apply,Coordinates.risk,path_chain m η (le_refl n)] at hr
  change (∫ x : Fin n → Obs,excessRisk I (μ : Measure Obs) loss (Chain.run (step m η) n start x: State) ∂Chain.law μ n) ≤ _
  apply hr.trans_eq
  push_cast;rw [mul_one,Real.log_exp];ring

end LastIterate.Regression
