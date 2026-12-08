module
public import LastIterate.Regression.Experiment

/-! The variance-floor witness uses independent observations on the actual
sample square. For an explicit step exceeding one, projection saturates
at the observed sign even when the previous state is at an endpoint. -/
@[expose] public section
namespace LastIterate.Regression
open Set MeasureTheory ProbabilityTheory Scalar Real
noncomputable def bottom : State := ⟨-1,le_rfl,by norm_num⟩
noncomputable def noise : Measure Obs := bernoulliMeasure (start,start) (start,bottom) ⟨1/2,by norm_num⟩
instance : IsProbabilityMeasure noise := by unfold noise; infer_instance
theorem noise_integral (f : Obs → ℝ) : (∫ z,f z ∂noise)=(f (start,start)+f (start,bottom))/2 := by
  rw [noise,integral_bernoulliMeasure]; simp only [smul_eq_mul]; ring
theorem noise_gap (w : ℝ) : excessRisk I noise loss w=w^2/2 := by
  have hr (x : ℝ) : populationRisk noise loss x = (x^2+1)/2 := by
    rw [populationRisk,noise_integral]; dsimp [loss,start,bottom]; ring
  have hm : IsMinOn (populationRisk noise loss) I 0 := by
    apply isMinOn_iff.mpr; intro v _; rw [hr,hr]; nlinarith only [sq_nonneg v]
  rw [excessRisk,optimalRisk_eq_of_min (show (0:ℝ)∈I from zero.2) hm,hr,hr]; ring

noncomputable def effective : Method → ℝ → ℝ
  | .false,η => min 1 η
  | .true,η => η/(1+η)
theorem effective_range (m : Method) {η : ℝ} (h : 0<η) : effective m η ∈ Ioc (0:ℝ) 1 := by
  cases m with
  | false => exact ⟨lt_min (by norm_num) h,min_le_left ..⟩
  | true => exact ⟨by dsimp [effective]; positivity,(div_le_iff₀ (by linarith : 0<1+η)).mpr (by linarith)⟩
theorem clip_mix (w y : State) {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    (clip ((1-u)*w+u*y):ℝ)=(1-u)*w+u*y := by
  apply clip_of_mem
  exact (convex_Icc (-1:ℝ) 1) w.2 y.2 (sub_nonneg.mpr h.2) h.1 (by ring)
theorem noise_step (m : Method) {η : ℝ} (hη : 0<η) (w y : State)
    (hy : (y:ℝ)=1 ∨ (y:ℝ)= -1) :
    (step m η w (start,y):ℝ)=(1-effective m η)*w+effective m η*y := by
  have hg := effective_range m hη
  cases m with
  | true =>
    change (clip (((w:ℝ)+η*1*y)/(1+η*1^2)):ℝ)=_
    rw [show ((w:ℝ)+η*1*y)/(1+η*1^2)=(1-effective .implicit η)*w+effective .implicit η*y by
      dsimp [effective]; field_simp [show 1+η≠0 by linarith]; ring]
    exact clip_mix w y ⟨hg.1.le,hg.2⟩
  | false =>
    have he : (w:ℝ)-η*slope w (start,y)=(1-η)*w+η*y := by dsimp [slope,start]; ring
    change (clip ((w:ℝ)-η*slope w (start,y)):ℝ)=_
    rw [he]
    by_cases h : η≤1
    · rw [effective,min_eq_right h]; exact clip_mix w y ⟨hη.le,h⟩
    · rw [effective,min_eq_left (le_of_not_ge h)]
      rcases hy with hy|hy <;> rw [hy]
      · have hq : 1≤(1-η)*(w:ℝ)+η*1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr w.2.2)]
        change max (-1) (min 1 ((1-η)*(w:ℝ)+η*1))=_
        rw [min_eq_left hq]; norm_num
      · have hq : (1-η)*(w:ℝ)+η*(-1) ≤ -1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr w.2.1)]
        rw [show (clip ((1-η)*(w:ℝ)+η*(-1)):ℝ)= -1 by
          change max (-1) (min 1 ((1-η)*(w:ℝ)+η*(-1)))= -1
          rw [min_eq_right (show (1-η)*(w:ℝ)+η*(-1)≤1 by linarith),max_eq_left hq]]
        ring

noncomputable def sqmean (m : Method) (η : ℝ) (n : ℕ) :=
  Chain.mean noise (step m η) (fun w ↦ (w:ℝ)^2) n start
theorem second_recursion (m : Method) {η : ℝ} (hη : 0<η) (n : ℕ) :
    sqmean m η (n+1) = (1-effective m η)^2*sqmean m η n + effective m η^2 := by
  let u := effective m η
  have hc : Continuous (fun w : State ↦ (w:ℝ)^2) := continuous_subtype_val.pow 2
  obtain ⟨B,hB⟩ := compact_bound hc
  have hr (w : State) : (∫ z,(step m η w z:ℝ)^2 ∂noise)=(1-u)^2*(w:ℝ)^2+u^2 := by
    rw [noise_integral,noise_step m hη w start (.inl rfl),noise_step m hη w bottom (.inr rfl)]
    dsimp [u,start,bottom]; ring
  let X := Chain.run (step m η) n start
  have hm : Measurable X := (Chain.run_meas (measurable_step m η) n).comp (measurable_const.prodMk measurable_id)
  have hi := (test_int (ν:=Chain.law noise n) hm hc.measurable hB).const_mul ((1-u)^2)
  rw [sqmean,Chain.mean_last _ hc.measurable hB (measurable_step m η)]
  simp_rw [hr]
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const]
  simp [sqmean,Chain.mean,u,X]

theorem second_formula (m : Method) {η : ℝ} (hη : 0<η) (n : ℕ) :
    let u := effective m η
    sqmean m η n=(1-u)^(2*n)+(u/(2-u))*(1-(1-u)^(2*n)) := by
  let u := effective m η
  have hd : 0<2-u := by dsimp [u]; linarith [(effective_range m hη).2]
  change _=(1-u)^(2*n)+u/(2-u)*(1-(1-u)^(2*n))
  induction n with
  | zero => simp [sqmean,Chain.mean_zero,start]
  | succ n ih =>
    rw [second_recursion m hη,ih,Nat.mul_succ,pow_add]
    change (1-u)^2*((1-u)^(2*n)+u/(2-u)*(1-(1-u)^(2*n)))+u^2=_
    field_simp [hd.ne']; ring

theorem noise_witness (m : Method) {η : ℝ} (hη : 0<η) (n : ℕ) :
    min 1 η/8 ≤ worst m η n := by
  let u := effective m η
  have hg := effective_range m hη
  change u ∈ Ioc (0:ℝ) 1 at hg
  have hd : 0<2-u := by linarith [hg.2]
  have hq : u/(2-u)≤1 := (div_le_iff₀ hd).mpr (by linarith [hg.2])
  have hfloor : u/(2-u)≤sqmean m η n := by
    rw [second_formula m hη]
    nlinarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr hg.2) (2*n)) (sub_nonneg.mpr hq)]
  have h₁ : min 1 η/2 ≤ u := by
    cases m with
    | false => change min 1 η/2≤min 1 η; linarith [lt_min (by norm_num : (0:ℝ)<1) hη]
    | true =>
      apply (le_div_iff₀ (show 0<1+η by linarith)).mpr
      nlinarith only [min_le_right (1:ℝ) η,mul_le_mul_of_nonneg_right (min_le_left 1 η) hη.le]
  have h₂ : u/2≤u/(2-u) := (le_div_iff₀ hd).mpr (by nlinarith only [sq_nonneg u])
  have he : expected noise m η n = sqmean m η n/2 := by
    unfold expected sqmean Chain.mean
    simp_rw [noise_gap]; exact integral_div ..
  apply le_trans _ (le_worst noise m η n)
  rw [he]; linarith only [h₁,h₂,hfloor]

end LastIterate.Regression
