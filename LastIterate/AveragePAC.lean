module

public import LastIterate.StoppedHoeffding
public import LastIterate.Excursion

/-! The second clause of Proposition avg: first localize around a true risk
minimizer, then stop the *loss* martingale and undo the stopping on the good
event. No diameter bound and no replacement by an abstract gradient oracle. -/

public section
namespace LastIterate
open MeasureTheory ProbabilityTheory Set Real

variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η G D : ℝ} {n : ℕ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem FiniteSampleRun.average_failure_le (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hconv : Convex ℝ H) (hn : 0 < n) (hη : 0 < η)
    (hG : 0 < G) (u : H) (hmin : IsMinOn (populationRisk μ loss) H u)
    (hD : ‖(x₀:E) - u‖ ≤ D) {a r : ℝ} (ha : 2 ≤ a) (hr : 0 ≤ r) :
    P.real {ω | D^2/(2*n*η) + η*G^2/2 + r/n <
      excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E)))} ≤
      exp (-(9/512)*a^2) + exp (-(r^2)/(2*n*(G*(D+a*(η*G)*sqrt n))^2)) := by
  classical
  let R := D+a*(η*G)*sqrt n
  let V (i : ℕ) (ω : Ω) := ‖(W i ω : E) - u‖
  let A (i : ℕ) : Set Ω := {ω | ∀ j ≤ i, V j ω < R}
  let X (i : ℕ) := (A i).indicator (lossNoise H μ loss W z u i)
  let hit := {ω | ∃ j ≤ n, R ≤ V j ω}
  let tail := {ω | r ≤ incrementSum X n ω}
  let bad := {ω | D^2/(2*n*η) + η*G^2/2 + r/n <
    excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E)))}
  have hDnn := (norm_nonneg _).trans hD
  have ha0 : 0 < a := by linarith only [ha]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hR : 0 < R := by dsimp [R]; positivity
  have hV (j : ℕ) (hj : j ≤ n) : Measurable[run.filtration j] (V j) :=
    ((continuous_subtype_val.sub continuous_const).norm.measurable).comp (run.adapted j hj)
  have hA (i : ℕ) (hi : i < n) : MeasurableSet[run.filtration i] (A i) := by
    have he : A i = ⋂ j ∈ Finset.range (i+1), {ω | V j ω < R} := by ext ω; simp [A]
    rw [he]
    apply Finset.measurableSet_biInter
    intro j hj
    have hji : j ≤ i := by simpa using hj
    exact measurableSet_lt ((hV j (hji.trans hi.le)).mono (run.filtration.mono hji) le_rfl) measurable_const
  have hlocal (i : ℕ) (ω : Ω) (hh : ω ∈ A i) : G * V i ω ≤ G * R :=
    mul_le_mul_of_nonneg_left (hh i le_rfl).le hG.le
  have ht : P.real tail ≤ exp (-(r^2)/(2*n*(G*R)^2)) := by
    apply azuma_terminal_of_mgf run.filtration X hn (mul_pos hG hR) (B := 2*(G*R)) _ _ _ hr
    · intro i hi
      exact (run.noise_measurable p hG.le u ⟨i,hi⟩).indicator (run.filtration.mono (Nat.le_succ i) _ (hA i hi))
    · intro i _
      apply Filter.Eventually.of_forall
      intro ω
      by_cases hh : ω ∈ A i
      · rw [show X i ω = lossNoise H μ loss W z u i ω from indicator_of_mem hh _]
        have hv : G*‖(W i ω:E) - u‖ ≤ G*R := hlocal i ω hh
        exact (p.abs_noise_le (W := W) (z := z) u hmin i ω).trans (by linarith only [hv])
      · simp [X, hh, mul_nonneg hG.le hR.le]
    · intro i hi t
      exact run.stopped_noise_mgf p hG.le u hmin ⟨i,hi⟩ (hA i hi) (mul_pos hG hR).le (hlocal i) t
  have hh : P.real hit ≤ exp (-(9/512)*a^2) := run.trajectory_excursion p hn hη hG ha u hmin hD
  have hsub : bad ≤ᵐ[P] hit ∪ tail := by
    filter_upwards [run.steps, run.initial] with ω hs hinit
    intro hbad
    by_cases hhit : ω ∈ hit
    · exact Or.inl hhit
    apply Or.inr
    have hactive (i : ℕ) (hi : i < n) : ω ∈ A i := fun j hj ↦
      lt_of_not_ge (fun h ↦ hhit ⟨j, hj.trans hi.le, h⟩)
    have hsum : incrementSum X n ω =
        (∑ i ∈ Finset.range n, excessRisk H μ loss (W i ω)) -
        (∑ i ∈ Finset.range n, (loss (W i ω) (z i ω) - loss u (z i ω))) := by
      unfold incrementSum
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ indicator_of_mem (hactive i (Finset.mem_range.mp hi)) _
    have hj := p.excessRisk_iterateAverage_le hconv hn (fun i _ ↦ (W i ω).property)
    have hdω : ‖(W 0 ω:E) - u‖ ≤ D := by rwa [hinit]
    have hb := hs.average_observed u.2 hη hn hdω
    change r ≤ incrementSum X n ω
    rw [hsum]
    change D^2/(2*n*η) + η*G^2/2 + r/n < _ at hbad
    have hnum : r/n < (∑ i ∈ Finset.range n, excessRisk H μ loss (W i ω)) / n -
        (∑ i ∈ Finset.range n, (loss (W i ω) (z i ω) - loss u (z i ω))) / n := by
      linarith only [hj, hb, hbad]
    rw [← sub_div] at hnum
    exact ((div_lt_div_iff_of_pos_right hn').mp hnum).le
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le hit tail).trans (add_le_add hh ht))

/-- Quantile form immediately before absorbing the mixed term. The proxy
in the stopped tail is GR, not 2GR. The localization constant 8 suffices. -/
theorem FiniteSampleRun.average_quantile (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (p : PopulationLossOn H μ loss G) (hconv : Convex ℝ H) (hn : 0 < n) (hη : 0 < η)
    (hG : 0 < G) (u : H) (hmin : IsMinOn (populationRisk μ loss) H u)
    (hD : ‖(x₀:E) - u‖ ≤ D) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | D^2/(2*n*η) + η*G^2/2 +
        G*(D+8*sqrt (log (exp 1/δ))*(η*G)*sqrt n)*sqrt (2*n*log (2/δ))/n <
        excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E)))} ≤ δ := by
  let L := log (exp 1/δ)
  let a := 8*sqrt L
  let b := G*(D+a*(η*G)*sqrt n)
  let r := b*sqrt (2*n*log (2/δ))
  have hL : 1 ≤ L := by
    dsimp [L]; rw [log_div (exp_pos _).ne' hδ.ne', log_exp]
    linarith only [log_nonpos hδ.le hδ1]
  have ha : 2 ≤ a := by
    have hh := Real.sqrt_le_sqrt hL
    rw [Real.sqrt_one] at hh
    dsimp [a]; linarith only [hh]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hD0 := (norm_nonneg _).trans hD
  have ha0 : 0 < a := by linarith only [ha]
  have hb : 0 < b := by dsimp only [b]; positivity
  have hlog : 0 ≤ log (2/δ) := log_nonneg ((one_le_div hδ).mpr (by linarith only [hδ1]))
  have harg : 0 ≤ 2*(n:ℝ)*log (2/δ) := by positivity
  have h1 : exp (-(9/512)*a^2) ≤ δ/2 := by
    have hsq := sq_sqrt (show 0 ≤ L by linarith only [hL])
    have he : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    calc
      _ ≤ exp (-L) := by apply exp_le_exp.mpr; dsimp [a]; nlinarith only [hsq, hL]
      _ = δ / exp 1 := by rw [exp_neg, exp_log (div_pos (exp_pos _) hδ)]; simp
      _ ≤ _ := div_le_div_of_nonneg_left hδ.le (by norm_num) he
  have h2 : exp (-(r^2)/(2*n*b^2)) = δ/2 := by
    have he : -(r^2)/(2*n*b^2) = -log (2/δ) := by
      dsimp [r]; rw [mul_pow, sq_sqrt harg]
      field_simp
    rw [he, exp_neg, exp_log (by positivity : 0 < 2/δ)]; simp
  have hh := run.average_failure_le p hconv hn hη hG u hmin hD ha
    (show 0 ≤ r from mul_nonneg hb.le (sqrt_nonneg _))
  exact hh.trans ((add_le_add h1 h2.le).trans_eq (by ring))

private theorem pac_rate_arithmetic {D G η N δ : ℝ}
    (hD : 0 ≤ D) (hG : 0 < G) (hη : 0 < η) (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    D^2/(2*N*η) + η*G^2/2 +
      G*(D+8*sqrt (log (exp 1/δ))*(η*G)*sqrt N)*sqrt (2*N*log (2/δ))/N ≤
      18*(D^2/(N*η) + η*G^2*log (exp 1/δ)) := by
  let L := log (exp 1/δ)
  have hL : 1 ≤ L := by
    dsimp [L]; rw [log_div (exp_pos _).ne' hδ.ne', log_exp]
    linarith only [log_nonpos hδ.le hδ1]
  have hL0 : 0 ≤ L := by linarith
  have he : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hlog : log (2/δ) ≤ L := log_le_log (by positivity) (div_le_div_of_nonneg_right he hδ.le)
  have hsqN := sq_sqrt hN.le
  have hsqL := sq_sqrt hL0
  have hs : sqrt (2*N*log (2/δ)) ≤ 2*sqrt N*sqrt L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, hsqN, hsqL]
    nlinarith only [mul_le_mul_of_nonneg_left hlog hN.le, mul_nonneg hN.le hL0]
  let b := G*(D+8*sqrt L*(η*G)*sqrt N)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hb) hN.le)).trans
  change D^2/(2*N*η) + η*G^2/2 + b*(2*sqrt N*sqrt L)/N ≤ 18*(D^2/(N*η)+η*G^2*L)
  dsimp only [b]
  field_simp [hN.ne', hη.ne']
  have hy : 0 ≤ (D - η*G*sqrt N*sqrt L)^2 := sq_nonneg _
  have hcap := mul_nonneg (mul_nonneg hN.le (sq_nonneg (η*G))) (sub_nonneg.mpr hL)
  nlinarith only [hy, hcap, sq_nonneg D,
    show (sqrt N)^2*(sqrt L)^2 = N*L by rw [hsqN, hsqL],
    show (η*G*sqrt N*sqrt L)^2 = (η*G)^2*N*L by simp only [mul_pow, hsqN, hsqL],
    mul_nonneg (mul_nonneg hN.le (sq_nonneg (η*G))) hL0]

/-- Probability clause of Proposition avg. The constant 18 is universal. -/
theorem PopulationLossOn.average_pac [ProperSpace E]
    (p : PopulationLossOn H μ loss G) (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (hn : 0 < n) (hη : 0 < η) (hG : 0 < G) (hclosed : IsClosed H) (hconv : Convex ℝ H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    (hD : Metric.infDist (x₀:E) (riskMinimizers H μ loss) ≤ D) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1-δ ≤ P.real {ω | excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E))) ≤
      18*(D^2/(n*η) + η*G^2*log (exp 1/δ))} := by
  obtain ⟨u, hu, hd⟩ := p.exists_minimizer_dist_le hG.le hclosed hatt hD
  let v : H := ⟨u, hu.1⟩
  have hmin : IsMinOn (populationRisk μ loss) H u := by
    apply isMinOn_iff.mpr
    intro x hx
    rw [show populationRisk μ loss u = optimalRisk H μ loss from hu.2]
    exact sub_nonneg.mp (excessRisk_nonneg hx hatt)
  have hq := run.average_quantile p hconv hn hη hG v hmin hd hδ hδ1
  have har := pac_rate_arithmetic ((norm_nonneg _).trans hd) hG hη (Nat.cast_pos.mpr hn) hδ hδ1
  let good := {ω | excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E))) ≤
      18*(D^2/(n*η) + η*G^2*log (exp 1/δ))}
  have hbad : P.real goodᶜ ≤ δ := by
    refine le_trans ?_ hq
    refine measureReal_mono ?_ (measure_ne_top P _)
    intro ω hh
    exact lt_of_le_of_lt har (lt_of_not_ge hh)
  have hcover := measureReal_union_le (μ := P) good goodᶜ
  rw [union_compl_self, probReal_univ] at hcover
  linarith only [hbad, hcover]

/-- Proposition `avg` in one declaration under the same input contract.
The two branches use the same loss, path, law, radius and stepsize. -/
theorem PopulationLossOn.average_guarantees [ProperSpace E] [SecondCountableTopology E]
    (p : PopulationLossOn H μ loss G) (run : FiniteSampleRun P μ H loss η G n x₀ seed W z)
    (hn : 0 < n) (hη : 0 < η) (hG : 0 < G) (hclosed : IsClosed H) (hconv : Convex ℝ H)
    (hatt : ∃ u ∈ H, IsMinOn (populationRisk μ loss) H u)
    (hD : Metric.infDist (x₀:E) (riskMinimizers H μ loss) ≤ D) :
    (∫ ω, excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E))) ∂P) ≤
      D^2/(2*n*η) + η*G^2/2 ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      1-δ ≤ P.real {ω | excessRisk H μ loss (iterateAverage n (fun i ↦ (W i ω : E))) ≤
        18*(D^2/(n*η) + η*G^2*log (exp 1/δ))} :=
  ⟨p.expected_average_le run hn hη hG.le hclosed hconv hatt hD,
   fun _ hδ hδ1 ↦ p.average_pac run hn hη hG hclosed hconv hatt hD hδ hδ1.le⟩

end LastIterate
