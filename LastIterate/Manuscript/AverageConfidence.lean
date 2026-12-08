module
public import LastIterate.Manuscript.ConfidenceScalar
public import LastIterate.Lower.SharpUpper
import all LastIterate.Manuscript.ConfidenceScalar
import all LastIterate.Averages

/-! Proposition `prop:average-confidence`, with the same entire public problem
under both laws, the random step a function of the independent seed, and the
old-iterate average. The proof uses precisely the two events in the paper. -/
public section
namespace LastIterate.ConfidenceScalar
open Set MeasureTheory ProbabilityTheory Real

noncomputable def confidenceRate (n : ℕ) (D G δ : ℝ) :=
  D*G*min 1 (sqrt (log (exp 1/δ)/n))

theorem rate_cap (n : ℕ) {D G : ℝ} (hD : 0≤D) (hG : 0≤G) (δ : ℝ) :
    confidenceRate n D G δ≤D*G := by
  unfold confidenceRate
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hD hG)).trans_eq (mul_one _)

theorem fourth_power {x : ℝ} (hx : 0≤x) : (x^(1/4:ℝ))^4=x := by
  rw [←rpow_natCast,←rpow_mul hx]
  norm_num

theorem sqrt_fourth {x : ℝ} (hx : 0≤x) : sqrt x=(x^(1/4:ℝ))^2 := by
  rw [sqrt_eq_rpow,←rpow_natCast,←rpow_mul hx]
  norm_num

theorem rate_small_confidence {n : ℕ} (_hn : 0<n) {D G : ℝ} (hD : 0<D) (hG : 0<G)
    {b : ℝ} (hb : 0<b) (hb1 : b<1) (hlog : log (exp 1/b)≤9) :
    confidenceRate n D G b≤D*G*(3/sqrt n) := by
  have hL := (WorstCase.log_delta hb hb1).trans' (by norm_num : (0:ℝ)≤1)
  have hS : sqrt (log (exp 1/b))≤3 := by
    exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num;exact hlog⟩
  unfold confidenceRate
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sqrt_div hL] at *
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right hS (sqrt_nonneg _))

section Rule
variable {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
variable {n : ℕ} {D G : ℝ}

/-- One law-blind rule, with prefix-adapted paths and independently chosen step.
The model requires (5) on every comparator, simultaneously, a.s. for every
law with zero as a minimizer of the stated public problem. -/
structure AverageRule (U : Type*) [mU : MeasurableSpace U] (ν : Measure U) (n : ℕ) where
  step : U→ℝ
  step_measurable : Measurable step
  positive : ∀ᵐ u ∂ν,0<step u
  W : ℕ→U×Sample n→ℝ
  adapted : ∀ i≤n, Measurable[sampleHistory (mU.comap Prod.fst)
    (fun j : Fin n ↦ (inferInstance : MeasurableSpace Obs).comap
      (fun w : U×Sample n ↦ w.2 j)) i] (W i)

def AverageRule.onLaw (R : AverageRule U ν n) (D G : ℝ) (μ : Measure Obs) : Prop :=
  ∀ᵐ ω ∂ν.prod (iid μ n),
    R.W 0 ω=D ∧ (∀ i≤n,R.W i ω∈SmallStep.ray) ∧
      HasSteps SmallStep.ray (fun i ↦ R.W i ω) (fun i v ↦ loss G v (read ω.2 i)) (R.step ω.1) G n

def AverageRule.admissible (R : AverageRule U ν n) (D G : ℝ) : Prop :=
  ∀ (μ : Measure Obs) [IsProbabilityMeasure μ],
    IsMinOn (populationRisk μ (loss G)) SmallStep.ray 0 → R.onLaw D G μ

noncomputable def AverageRule.gap (R : AverageRule U ν n) (G : ℝ) (μ : Measure Obs)
    (ω : U×Sample n) :=
  excessRisk SmallStep.ray μ (loss G) (iterateAverage n (fun i ↦ R.W i ω))

/-- The new proposition in the manuscript, with explicit universal c=1/32. -/
theorem average_confidence (hn : 2≤n) (hD : 0<D) (hG : 0<G)
    (R : AverageRule U ν n) (hR : R.admissible D G) :
    ∃ (μ : Measure Obs), IsProbabilityMeasure μ ∧
      IsMinOn (populationRisk μ (loss G)) SmallStep.ray 0 ∧
      ∃ δ : ℝ, (δ=1/8 ∨ δ=(4:ℝ)⁻¹^n) ∧
        δ<(ν.prod (iid μ n)).real
          {w | (1/32:ℝ)*(n:ℝ)^(1/4:ℝ)*confidenceRate n D G δ < R.gap G μ w} := by
  have hn₂ : (2:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := by linarith
  have hn' : 0<n := by omega
  let q := (n:ℝ)^(1/4:ℝ)
  have hq : 0<q := rpow_pos_of_pos hn₀ _
  have hq4 : q^4=n := fourth_power hn₀.le
  have hq2 : sqrt (n:ℝ)=q^2 := sqrt_fourth hn₀.le
  have hq1 : 1≤q := by
    dsimp [q]
    exact one_le_rpow (by linarith) (by norm_num)
  let τ := D/(G*q^3)
  have hτ : 0<τ := by dsimp [τ];positivity
  let B : Set U := {u | R.step u≤τ}
  have hB : MeasurableSet B := measurableSet_le R.step_measurable measurable_const
  have hτG : (n:ℝ)*τ*G^2=D*G*q := by
    rw [←hq4]
    dsimp [τ]
    field_simp
  by_cases hmedian : (1/2:ℝ)≤ν.real B
  · let a := G/(2*q)
    have ha : 0<a := by dsimp [a];positivity
    have haG : a≤G := by
      dsimp [a]
      rw [div_le_iff₀ (by positivity : 0<2*q)]
      nlinarith only [mul_le_mul_of_nonneg_left hq1 hG.le,hG]
    let z₀ := atSlope a G ha.le hG haG
    let μ := Measure.dirac z₀
    let P := ν.prod (iid μ n)
    have hmin : IsMinOn (populationRisk μ (loss G)) SmallStep.ray 0 :=
      slope_min le_rfl (fun _ h ↦ h) a G ha.le hG haG
    refine ⟨μ,inferInstanceAs (IsProbabilityMeasure (Measure.dirac z₀)),hmin,1/8,Or.inl rfl,?_⟩
    have hRμ := hR μ hmin
    have hdata := deterministic_observations (n:=n) ν z₀
    have hτa : (n:ℝ)*(τ*a)=D/2 := by
      rw [←hq4]
      dsimp [τ,a]
      field_simp
    have hlog : log (exp 1/(1/8:ℝ))≤9 := by
      rw [show exp 1/(1/8:ℝ)=exp 1*8 by ring,log_mul (exp_ne_zero _) (by norm_num),log_exp]
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    have hthreshold : (1/32:ℝ)*q*confidenceRate n D G (1/8)<a*D/2 := by
      have hrate := rate_small_confidence hn' hD hG (b:=1/8) (by norm_num) (by norm_num) hlog
      rw [hq2] at hrate
      calc
        _ ≤ (1/32:ℝ)*q*(D*G*(3/q^2)) := mul_le_mul_of_nonneg_left hrate (by positivity)
        _ < a*D/2 := by dsimp [a];field_simp; nlinarith only [mul_pos hD hG]
    have hsub : ∀ᵐ w ∂P, w∈Prod.fst ⁻¹' B →
        w∈{w | (1/32:ℝ)*q*confidenceRate n D G (1/8)<R.gap G μ w} := by
      filter_upwards [hRμ,hdata] with w hw hz hseed
      have hstep := hw.2.2
      have hsmall : R.step w.1≤τ := hseed
      have hlin : HasSteps SmallStep.ray (fun i ↦ R.W i w) (fun _ v ↦ a*v) (R.step w.1) G n := by
        intro i hi u hu
        have hv (v : ℝ) : loss G v (read w.2 i)=a*v := by
          rw [hz i hi]
          dsimp [z₀,atSlope,loss]
          field_simp
        simpa only [hv] using hstep i hi u hu
      have hslow := slow_ray_path hw.2.1 hw.1 hlin
      have hstates (i : ℕ) (hi : i<n) : D/2≤R.W i w := by
        have hi' : (i:ℝ)≤n := by exact_mod_cast hi.le
        have hh : (i:ℝ)*(R.step w.1*a)≤D/2 := calc
          _ ≤ (i:ℝ)*(τ*a) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsmall ha.le) (Nat.cast_nonneg _)
          _ ≤ (n:ℝ)*(τ*a) := mul_le_mul_of_nonneg_right hi' (by positivity)
          _ = D/2 := hτa
        linarith only [hslow i hi.le,hh]
      have hav := average_ge hn' hstates
      have hg : R.gap G μ w=a*iterateAverage n (fun i ↦ R.W i w) :=
        slope_excess le_rfl (fun _ h ↦ h) a G ha.le hG haG _
      exact hthreshold.trans_le (by rw [hg]; nlinarith only [mul_le_mul_of_nonneg_left hav ha.le])
    have hbound := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
    change P.real (Prod.fst ⁻¹' B)≤
      P.real {w | (1/32:ℝ)*q*confidenceRate n D G (1/8)<R.gap G μ w} at hbound
    rw [seed_event ν μ B hB] at hbound
    exact (show (1/8:ℝ)<1/2 by norm_num).trans_le (hmedian.trans hbound)
  · let μ := biased
    let P := ν.prod (iid μ n)
    have hmin : IsMinOn (populationRisk μ (loss G)) SmallStep.ray 0 :=
      biased_min le_rfl (fun _ h ↦ h) hG.le
    refine ⟨μ,inferInstanceAs (IsProbabilityMeasure biased),hmin,(1/4:ℝ)^n,
      Or.inr (by norm_num),?_⟩
    have hRμ := hR μ hmin
    have hpos : ∀ᵐ w ∂P,0<R.step w.1 :=
      (measurePreserving_fst (μ:=ν) (ν:=iid μ n)).quasiMeasurePreserving.ae R.positive
    have hcomp : (1/2:ℝ)<ν.real Bᶜ := by
      rw [probReal_compl_eq_one_sub hB]
      linarith only [lt_of_not_ge hmedian]
    let C := adverseBlock n 0 (n-1) (by omega)
    have hmeasure : (1/4:ℝ)^n<P.real (Bᶜ ×ˢ C) := by
      change _ < (ν.prod (iid biased n)).real (Bᶜ ×ˢ adverseBlock n 0 (n-1) (by omega))
      rw [seeded_adverse]
      have hpp : 0<(1/4:ℝ)^(n-1) := by positivity
      rw [show n=n-1+1 by omega,pow_succ]
      -- The power on the right retains n-1.
      simp only [Nat.add_sub_cancel] 
      nlinarith only [mul_lt_mul_of_pos_right hcomp hpp,hpp]
    have hthreshold : (1/32:ℝ)*q*confidenceRate n D G ((1/4:ℝ)^n)<D*G*q/8 := by
      have hh := mul_le_mul_of_nonneg_left
        (rate_cap n hD.le hG.le ((1/4:ℝ)^n)) (show 0≤(1/32:ℝ)*q by positivity)
      nlinarith only [hh,mul_pos (mul_pos hD hG) hq]
    have hsub : ∀ᵐ w ∂P, w∈Bᶜ ×ˢ C →
        w∈{w | (1/32:ℝ)*q*confidenceRate n D G ((1/4:ℝ)^n)<R.gap G μ w} := by
      filter_upwards [hRμ,hpos] with w hw hη hmem
      have hbig : τ<R.step w.1 := lt_of_not_ge hmem.1
      have hpath (i : ℕ) (hi : i<n) : R.W i w=D+i*(R.step w.1*G) := by
        apply negative_ray_prefix hη.le hG.le hw.2.1 hw.1 hw.2.2 hi.le
        intro j hj
        simpa only [Nat.zero_add] using adverse_read hmem.2 j (show j<n-1 by omega)
      have hav := arithmetic_average hn' D (R.step w.1*G) hpath
      have hg : R.gap G μ w=G*iterateAverage n (fun i ↦ R.W i w)/2 :=
        biased_excess le_rfl (fun _ h ↦ h) hG.le _
      have hlow : D*G*q/8≤R.gap G μ w := by
        rw [hg,hav]
        calc
          _ = (n:ℝ)*τ*G^2/8 := by rw [hτG]
          _ ≤ ((n:ℝ)-1)*τ*G^2/4 := by
            nlinarith only [mul_le_mul_of_nonneg_right (show (n:ℝ)≤2*((n:ℝ)-1) by linarith) (show 0≤τ*G^2 by positivity)]
          _ ≤ ((n:ℝ)-1)*R.step w.1*G^2/4 := by gcongr; linarith
          _ ≤ _ := by nlinarith only [mul_nonneg hG.le hD.le]
      exact hthreshold.trans_le hlow
    have hbound := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
    exact hmeasure.trans_le hbound

end Rule
end LastIterate.ConfidenceScalar
