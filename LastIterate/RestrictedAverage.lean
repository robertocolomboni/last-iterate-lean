module
public import LastIterate.AverageTuning

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/

public section
namespace LastIterate
open MeasureTheory ProbabilityTheory Real Set Metric

variable {E Z Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace Z] [MeasurableSpace Ω]
    {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {H K : Set E} {loss : E → Z → ℝ} {η G D : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem PopulationLossOn.restrict_convex (p : PopulationLossOn H μ loss G)
    (hs : K ⊆ H) (hk : Convex ℝ K) (hne : K.Nonempty) : PopulationLossOn K μ loss G := by
  let incl (x : K) : H := ⟨x,hs x.2⟩
  have hm : Measurable incl := measurable_subtype_coe.subtype_mk
  obtain ⟨a,ha⟩ := hne
  exact ⟨p.joint_measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd),
    fun s ↦ (p.sample_convex s).subset hs hk,
    fun x hx y hy ↦ p.sample_lipschitz x (hs hx) y (hs hy),
    a,ha,p.integrable (hs ha)⟩

variable [BorelSpace E]

/-- No exit event or stopping time: the same bound holds on every history. -/
theorem FiniteSampleRun.bounded_average_failure (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hconv : Convex ℝ H) (hn : 0 < n) (hη : 0 < η)
    (hG : 0 < G) (u : H) (hmin : IsMinOn (populationRisk μ loss) H u)
    (hD : ‖(x₀:E) - u‖ ≤ D) {R : ℝ} (hR : 0 < R) (hall : ∀ x : H, ‖(x:E)-u‖ ≤ R)
    {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | D^2/(2*n*η) + η*G^2/2 + r/n <
      excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω:E)))} ≤
      exp (-(r^2)/(2*n*(G*R)^2)) := by
  let X := lossNoise H μ loss W z u
  have hb (i : ℕ) (ω : Ω) := mul_le_mul_of_nonneg_left (hall (W i ω)) hG.le
  have tail : P.real {ω | r ≤ incrementSum X n ω} ≤ exp (-(r^2)/(2*n*(G*R)^2)) := by
    apply azuma_terminal_of_mgf run.filtration X hn (mul_pos hG hR) (B := 2*(G*R)) _ _ _ hr
    · exact fun i hi ↦ run.noise_measurable p hG.le u ⟨i,hi⟩
    · intro i _
      exact Filter.Eventually.of_forall fun ω ↦ (p.abs_noise_le (W := W) (z := z) u hmin i ω).trans
        (by linarith only [hb i ω])
    · intro i hi t
      simpa [X] using run.stopped_noise_mgf p hG.le u hmin ⟨i,hi⟩ MeasurableSet.univ
        (mul_pos hG hR).le (fun ω _ ↦ hb i ω) t
  apply le_trans ?_ tail
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [run.steps,run.initial] with ω hs hinit
  intro hbad
  have hd : ‖(W 0 ω:E)-u‖ ≤ D := by rwa [hinit]
  have ho := hs.average_observed u.2 hη hn hd
  have hj := p.excessRisk_iterateAverage_le hconv hn (fun i _ ↦ (W i ω).2)
  change D^2/(2*n*η) + η*G^2/2 + r/n < _ at hbad
  change r ≤ ∑ i ∈ Finset.range n, (excessRisk H μ loss (W i ω) - (loss (W i ω) (z i ω) - loss u (z i ω)))
  rw [Finset.sum_sub_distrib]
  apply ((div_le_div_iff_of_pos_right (Nat.cast_pos (α := ℝ).mpr hn)).mp)
  rw [sub_div]
  linarith only [ho,hj,hbad]

/-- The *same run* and stepsize give the expected rate and all confidence
levels. The excess in both clauses is measured against the original H. -/
theorem PopulationLossOn.average_confidence_independent [ProperSpace E] [SecondCountableTopology E]
    (p : PopulationLossOn H μ loss G) (hn : 0 < n) (hDpos : 0 < D) (hG : 0 < G)
    (hclosed : IsClosed H) (hconv : Convex ℝ H) (x : H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    (hD : Metric.infDist (x:E) (riskMinimizers H μ loss) ≤ D)
    (W' : ℕ → Ω → (H ∩ closedBall (x:E) D : Set E))
    (run : FiniteSampleRun P μ (H ∩ closedBall (x:E) D) loss (D/(G*sqrt n)) G n
      ⟨(x:E), x.2, Metric.mem_closedBall_self hDpos.le⟩ seed W' z) :
    (∫ ω, excessRisk H μ loss (iterateAverage n (fun i ↦ (W' i ω:E))) ∂P) ≤ D*G/sqrt n ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      1-δ ≤ P.real {ω | excessRisk H μ loss (iterateAverage n (fun i ↦ (W' i ω:E))) ≤
        4*D*G*min 1 (sqrt (log (exp 1/δ)/n))} := by
  let K := H ∩ closedBall (x:E) D
  let η := D/(G*sqrt n)
  let x' : K := ⟨(x:E), x.2, Metric.mem_closedBall_self hDpos.le⟩
  obtain ⟨u,hu,hd⟩ := p.exists_minimizer_dist_le hG.le hclosed hatt hD
  have hdist : dist (x:E) u ≤ D := by rwa [dist_eq_norm]
  let v : K := ⟨u,hu.1,by rw [Metric.mem_closedBall,dist_comm]; exact hdist⟩
  have hv : IsMinOn (populationRisk μ loss) K u := isMinOn_iff.mpr fun y hy ↦ by
    rw [show populationRisk μ loss u = optimalRisk H μ loss from hu.2]
    exact sub_nonneg.mp (excessRisk_nonneg hy.1 hatt)
  have he : optimalRisk K μ loss = optimalRisk H μ loss := (optimalRisk_eq_of_min v.2 hv).trans hu.2
  have hexc (y : E) : excessRisk H μ loss y = excessRisk K μ loss y := by simp [excessRisk,he]
  have hh : Convex ℝ K := hconv.inter (convex_closedBall _ _)
  have pk := p.restrict_convex (K := K) inter_subset_left hh ⟨x',x'.2⟩
  have hk : IsClosed K := hclosed.inter isClosed_closedBall
  have huv : u ∈ riskMinimizers K μ loss := ⟨v.2,by simpa only [he] using hu.2⟩
  have hi : infDist (x:E) (riskMinimizers K μ loss) ≤ D := (infDist_le_dist_of_mem huv).trans hdist
  have hall (y : K) : ‖(y:E)-u‖ ≤ 2*D := by
    rw [← dist_eq_norm]
    exact (dist_triangle (y:E) (x:E) u).trans (by linarith only [Metric.mem_closedBall.mp y.2.2,hdist])
  simp_rw [hexc]
  refine ⟨pk.expected_average_tuned (x₀ := x') run hn hDpos hG hk hh ⟨u,v.2,hv⟩ hi, ?_⟩
  intro δ hδ hδ1
  let L := log (exp 1/δ)
  have hL : 1 ≤ L := by
    dsimp [L]; rw [log_div (exp_pos _).ne' hδ.ne',log_exp]
    linarith only [log_nonpos hδ.le hδ1]
  have hL0 : 0 ≤ L := by linarith
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs := sqrt_pos.mpr hN
  have het : 0 < η := div_pos hDpos (mul_pos hG hs)
  by_cases hbig : (n:ℝ) ≤ L
  · rw [min_eq_left (show 1 ≤ sqrt (L/n) by rw [← sqrt_one]; exact sqrt_le_sqrt ((one_le_div hN).mpr hbig))]
    have hcap (ω : Ω) := iterateAverage_mem hh hn (fun i _ ↦ (W' i ω).2)
    have hb (ω : Ω) : excessRisk K μ loss (iterateAverage n (fun i ↦ (W' i ω:E))) ≤ 4*D*G*1 := by
      rw [excessRisk,optimalRisk_eq_of_min v.2 hv]
      have h := (le_abs_self _).trans (pk.abs_risk_sub_le (hcap ω) v.2)
      exact h.trans ((mul_le_mul_of_nonneg_left (hall ⟨_,hcap ω⟩) hG.le).trans
        (by nlinarith only [mul_nonneg hDpos.le hG.le]))
    rw [show {ω | _ ≤ 4*D*G*1} = Set.univ from Set.eq_univ_of_forall hb,probReal_univ]
    linarith only [hδ]
  · rw [min_eq_right (show sqrt (L/n) ≤ 1 by rw [← sqrt_one]; exact sqrt_le_sqrt ((div_le_one hN).mpr (le_of_not_ge hbig)))]
    let r := (G*(2*D))*sqrt (2*n*L)
    have h2D : 0 < 2*D := by positivity
    have harg : 0 ≤ 2*(n:ℝ)*L := by positivity
    have htail := run.bounded_average_failure pk hh hn het hG v hv hd h2D hall
      (show 0 ≤ r by dsimp [r]; positivity)
    have he' : -(r^2)/(2*n*(G*(2*D))^2) = -L := by
      dsimp [r]; rw [mul_pow,sq_sqrt harg]; field_simp
    have hexp : exp (-L) ≤ δ := by
      rw [exp_neg, exp_log (div_pos (exp_pos _) hδ)]
      simp only [inv_div]
      exact div_le_self hδ.le (Real.one_le_exp zero_le_one)
    have base : D^2/(2*n*η)+η*G^2/2 = D*G/sqrt n := by
      dsimp [η]; field_simp; nlinarith only [sq_sqrt hN.le]
    have hs2 : sqrt 2 ≤ 3/2 := (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    have hsL : 1 ≤ sqrt L := by simpa using sqrt_le_sqrt hL
    have hrate : D^2/(2*n*η)+η*G^2/2+r/n ≤ 4*D*G*sqrt (L/n) := by
      rw [base,sqrt_div hL0]
      dsimp [r]; rw [sqrt_mul (show 0 ≤ 2*(n:ℝ) by positivity),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hs).mpr
      rw [add_mul,div_mul_cancel₀ _ hs.ne',div_mul_eq_mul_div]
      have hcancel : G*(2*D)*(sqrt 2*sqrt n*sqrt L)*sqrt n/(n:ℝ) = (2*sqrt 2*sqrt L)*(D*G) := by
        field_simp; nlinarith only [sq_sqrt hN.le]
      rw [hcancel]
      nlinarith only [mul_le_mul_of_nonneg_right hsL (mul_nonneg hDpos.le hG.le),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 (sqrt_nonneg L)) (mul_nonneg hDpos.le hG.le)]
    rw [he'] at htail
    let good := {ω | excessRisk K μ loss (iterateAverage n (fun i ↦ (W' i ω:E))) ≤ 4*D*G*sqrt (L/n)}
    have hbad : P.real goodᶜ ≤ δ := (measureReal_mono (fun ω h ↦ lt_of_le_of_lt hrate (lt_of_not_ge h))
      (measure_ne_top P _)).trans (htail.trans hexp)
    have cover := measureReal_union_le (μ := P) good goodᶜ
    rw [union_compl_self,probReal_univ] at cover
    linarith only [hbad,cover]
end LastIterate
