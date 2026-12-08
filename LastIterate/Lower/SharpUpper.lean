module
public import LastIterate.Lower.WorstCase
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.SmallStep
public import LastIterate.Localization.MeanTransfer

/-! Translate the quantifiers in the main rates to the actual supremum of
mean/upper quantile over the manuscript's public-input problem class. -/
@[expose] public section
namespace LastIterate.WorstCase
open Set MeasureTheory Real
variable {d n : ℕ} {D G η δ : ℝ} {A : Learner d n D G η}

noncomputable def meanRate (n : ℕ) (D G η : ℝ) := min (D*G) (D^2/(n*η))+η*G^2
noncomputable def quantRate (n : ℕ) (D G η δ : ℝ) :=
  min (D*G) (D^2/(n*η))+η*G^2*min (n:ℝ) (log (exp 1/δ))
abbrev FixedMean (d : ℕ) (K : ℝ) :=
  ∀ {D G η : ℝ} {n : ℕ} (hn : 0<n) (A : Learner d n D G η),0<D → 0<G → 0<η →
    Admissible (D:=D) (G:=G) (η:=η) hn A →
      ∀ I : Instance d D G,mean (η:=η) A I ≤ K*(D^2/(n*η)+η*G^2)

theorem mean_cap {hn : 0<n} (ha : Admissible (D:=D) (G:=G) (η:=η) hn A)
    (hη : 0≤η) (hG : 0≤G) (I : Instance d D G) : mean (η:=η) A I≤D*G+n*η*G^2 := by
  have hc := deterministic_cap ha hη hG I
  have hi : Integrable (perf (η:=η) A I) (experiment (η:=η) A I) := by
    apply (integrable_const (D*G+n*η*G^2)).mono' (prob_measurable ha hG I).aestronglyMeasurable
    filter_upwards [hc] with w h; rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2
  simpa [mean] using (integral_mono_ae hi (integrable_const (D*G+n*η*G^2)) (hc.mono fun _ h ↦ h.2))
theorem quant_of_confidence (I : Instance d D G) (b : ℝ) (hb : 0≤b)
    (hh : 1-δ≤(experiment (η:=η) A I).real {w | perf (η:=η) A I w ≤ b}) :
    quant (η:=η) A δ I≤b := by
  unfold quant SmallStep.upperQuantile
  apply csInf_le
  · exact ⟨0,fun _ h ↦ h.1⟩
  · exact ⟨hb,hh⟩
theorem quant_cap {hn : 0<n} (ha : Admissible (D:=D) (G:=G) (η:=η) hn A)
    (hη : 0≤η) (hG : 0≤G) (hD : 0≤D) (hδ : 0≤δ) (I : Instance d D G) :
    quant (η:=η) A δ I≤D*G+n*η*G^2 := by
  apply quant_of_confidence I _ (by positivity)
  have hh : {w | perf (η:=η) A I w≤D*G+n*η*G^2} =ᵐ[experiment (η:=η) A I] univ := by
    filter_upwards [deterministic_cap ha hη hG I] with w hw; simp [hw.2]
  rw [measureReal_congr hh,probReal_univ]; linarith

theorem ambient_meas (d : ℕ) : instMeasurableSpaceAmbient d = WithLp.measurableSpace 2 (Fin d → ℝ) :=
  (@BorelSpace.measurable_eq (Ambient d) _ (WithLp.measurableSpace 2 (Fin d → ℝ)) inferInstance).symm
theorem fixed_mean_of_expected {K : ℝ} (hK : 0<K) (hh : InitialExpected.{0,0} K) (hd : 0<d) :
    ∃ C : ℝ,0<C ∧ FixedMean d C := by
  let k := (d:ℝ)^2/log (exp 1*d)
  have hlog : 1≤log (exp 1*d) := by
    rw [log_mul (exp_pos _).ne' (Nat.cast_ne_zero.mpr hd.ne'),log_exp]
    linarith [log_nonneg (Nat.one_le_cast.mpr hd : (1:ℝ)≤d)]
  have hk : 0≤k := div_nonneg (sq_nonneg _) (by linarith)
  refine ⟨K*(1+k),by positivity,?_⟩
  intro D G η n hn A hD hG hη hA I
  have hr := finite_sample_run hA I; have hl := I.data
  rw [ambient_meas] at hr hl
  have hm := hh hr hl hη hG I.convex I.closed I.attained I.within hd hn
  change mean (η:=η) A I≤K*(D^2/(n*η)+η*G^2*k) at hm
  apply hm.trans
  nlinarith only [mul_nonneg (mul_nonneg hK.le hk) (show 0≤D^2/(n*η) by positivity),mul_nonneg hK.le (show 0≤η*G^2 by positivity)]

theorem log_delta {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) : 1≤log (exp 1/δ) := by
  rw [log_div (exp_pos _).ne' hδ.ne',log_exp]
  linarith [log_nonpos hδ.le hδ'.le]
theorem fixed_probability {K : ℝ} (hK : 0<K) (hp : InitialConfidence.{0,0} K) (hd : 0<d) :
    ∃ C : ℝ,0<C ∧ ∀ {D G η δ : ℝ} {n : ℕ} (hn : 0<n) (A : Learner d n D G η),
      0<G → 0<η → Admissible (D:=D) (G:=G) (η:=η) hn A → 0<δ → δ<1 →
      ∀ I : Instance d D G,1-δ≤(experiment (η:=η) A I).real
        {w | perf (η:=η) A I w≤C*(D^2/(n*η)+η*G^2*log (exp 1/δ))} := by
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hl := log_nonneg (Nat.one_le_cast.mpr hd : (1:ℝ)≤d)
  let j := (d:ℝ)*sqrt d
  have hj : 0≤j := by dsimp [j];positivity
  let H := (d:ℝ)^2+j*(1+log d)
  have hH : 0≤H := by dsimp [H]; positivity
  refine ⟨K*(1+H),by positivity,?_⟩
  intro D G η δ n hn A hG hη hA hδ hδ' I
  let t := log (exp 1/δ)
  have ht : 1≤t := log_delta hδ hδ'
  let a := D^2/(n*η)
  let b := η*G^2
  have ha : 0≤a := by dsimp [a];positivity
  have hb : 0≤b := by dsimp [b];positivity
  have he : log (exp 1*d/δ)=log d+t := by
    dsimp [t]; rw [← log_mul hd₀.ne' (by positivity : exp 1/δ≠0)]; congr 1; ring
  have hw : (d:ℝ)^2+j*(log d+t)≤H*t := by
    dsimp [H]
    nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (d:ℝ)),mul_le_mul_of_nonneg_left ht (mul_nonneg hj hl)]
  have hr := finite_sample_run hA I; have hp₀ := I.data
  rw [ambient_meas] at hr hp₀
  have hp' := (hp hr hp₀ hη hG I.convex I.closed I.attained I.within hd hn δ hδ hδ').2
  let U := K*(a+b*((d:ℝ)^2+j*(log d+t)))
  rw [he] at hp'
  have hu : U≤K*(1+H)*(a+b*t) := by
    dsimp [U]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hb) hK.le,
       mul_nonneg (mul_nonneg hK.le hH) ha,mul_nonneg (mul_nonneg hK.le hb) (zero_le_one.trans ht)]
  exact hp'.trans (measureReal_mono (fun w (hw' : perf (η:=η) A I w≤U) ↦ hw'.trans hu))

theorem fixed_confidence {K : ℝ} (hK : 0<K) (hp : InitialConfidence.{0,0} K) (hd : 0<d) :
    ∃ C : ℝ,0<C ∧ ∀ {D G η δ : ℝ} {n : ℕ} (hn : 0<n) (A : Learner d n D G η),
      0<D → 0<G → 0<η → Admissible (D:=D) (G:=G) (η:=η) hn A → 0<δ → δ<1 →
      ∀ I : Instance d D G,quant (η:=η) A δ I≤C*(D^2/(n*η)+η*G^2*log (exp 1/δ)) := by
  obtain ⟨C,hC,h⟩ := fixed_probability hK hp hd
  refine ⟨C,hC,?_⟩; intro D G η δ n hn A _ hG hη hA hδ hδ' I
  have hl := zero_le_one.trans (log_delta hδ hδ')
  exact quant_of_confidence I _ (by positivity) (h hn A hG hη hA hδ hδ' I)

end LastIterate.WorstCase
