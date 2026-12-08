module
public import LastIterate.Manuscript.AverageConfidence
public import LastIterate.Schedules.Main
import all LastIterate.Manuscript.ConfidenceScalar
import all LastIterate.Manuscript.AverageConfidence
import all LastIterate.Schedules.Walk

/-! Scalar lower-bound experiment in Proposition `prop:constant-confidence`.
Nothing about the observation law changes the common projected affine update. -/
public section
namespace LastIterate.ConfidenceScalar
open Set MeasureTheory ProbabilityTheory Real Schedules

noncomputable def boundedPath (D G η : ℝ) (z : ℕ→Obs) : ℕ→ℝ
  | 0 => D
  | i+1 => clip D (boundedPath D G η z i-η*(G*(z i:ℝ)))

theorem bounded_mem {D : ℝ} (hD : 0≤D) (G η : ℝ) (z : ℕ→Obs) :
    ∀ i, boundedPath D G η z i∈Icc 0 D
  | 0 => ⟨hD,le_rfl⟩
  | _+1 => clip_mem hD _

theorem bounded_slow {D G η a : ℝ} (hD : 0≤D) (hη : 0≤η) (ha : 0≤a)
    {z : ℕ→Obs} {n : ℕ} (hz : ∀ i<n,G*(z i:ℝ)=a) :
    D-(n:ℝ)*η*a≤boundedPath D G η z n := by
  induction n with
  | zero => simp [boundedPath]
  | succ n ih =>
    rw [boundedPath,hz n (by omega)]
    have hm := (bounded_mem hD G η z n).2
    have hdown : boundedPath D G η z n-η*a≤D := by linarith only [hm,mul_nonneg hη ha]
    have hclip : boundedPath D G η z n-η*a≤clip D (boundedPath D G η z n-η*a) :=
      le_min (le_max_left ..) hdown
    rw [Nat.cast_succ]
    nlinarith only [ih (fun i hi ↦ hz i (by omega)),hclip]

theorem bounded_suffix {D G η : ℝ} (hD : 0≤D) (hG : 0≤G) (hη : 0≤η)
    {z : ℕ→Obs} (s k : ℕ) (hz : ∀ i<k,z (s+i)=minus) :
    min D ((k:ℝ)*η*G)≤boundedPath D G η z (s+k) := by
  induction k with
  | zero => simp only [Nat.cast_zero,zero_mul,add_zero,min_eq_right hD];exact (bounded_mem hD G η z s).1
  | succ k ih =>
    change min D ((↑(k+1:ℕ):ℝ)*η*G) ≤
      clip D (boundedPath D G η z (s+k)-η*(G*(z (s+k):ℝ)))
    rw [hz k (by omega)]
    have hprev := ih (fun i hi ↦ hz i (by omega))
    have h₀ := (bounded_mem hD G η z (s+k)).1
    -- The clip input is nonnegative after the adverse move.
    simp only [minus,mul_neg,sub_neg_eq_add,mul_one]
    rw [clip,max_eq_left (add_nonneg h₀ (by positivity)),Nat.cast_succ]
    by_cases h : D≤(k:ℝ)*η*G
    · rw [min_eq_left h] at hprev
      have hh : D≤boundedPath D G η z (s+k)+η*G := by linarith only [hprev,mul_nonneg hη hG]
      rw [min_eq_right hh]
      exact min_le_left .. 
    · rw [min_eq_right (le_of_not_ge h)] at hprev
      rw [min_comm (boundedPath D G η z (s+k)+η*G) D]
      apply min_le_min le_rfl
      linarith only [hprev]

theorem bounded_path_measurable {n : ℕ} (D G : ℝ) (i : ℕ) :
    Measurable (fun w : ℝ×Sample n ↦ boundedPath D G w.1 (read w.2) i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    change Measurable (fun w : ℝ×Sample n ↦
      min (max (boundedPath D G w.1 (read w.2) i-w.1*(G*(read w.2 i:ℝ))) 0) D)
    exact ((ih.sub (measurable_fst.mul (measurable_const.mul
      (measurable_subtype_coe.comp ((read_measurable i).comp measurable_snd))))).max measurable_const).min measurable_const

noncomputable def boundedGap {n : ℕ} (D G : ℝ) (μ : Measure Obs) (ω : ℝ×Sample n) :=
  excessRisk (Icc 0 D) μ (loss G) (boundedPath D G ω.1 (read ω.2) n)

theorem bounded_log_small : log (exp 1/(1/16:ℝ))≤16 := by
  rw [show exp 1/(1/16:ℝ)=exp 1*16 by ring,log_mul (exp_ne_zero _) (by norm_num),log_exp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]

theorem bounded_log_large {k : ℕ} (hk : 1≤k) :
    log (exp 1/((1/4:ℝ)^k/4))≤9*k := by
  have h4 : (0:ℝ)<4 := by norm_num
  have hpow : 0<(1/4:ℝ)^k := by positivity
  rw [log_div (exp_ne_zero _) (by positivity : (1/4:ℝ)^k/4≠0),log_exp,
    log_div hpow.ne' h4.ne',log_pow,log_div (by norm_num) h4.ne',log_one,zero_sub]
  have hlog := log_le_sub_one_of_pos h4
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  nlinarith only [hlog,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k : (0:ℝ)≤k),hk']

theorem rate_from_log {n : ℕ} {D G δ C : ℝ} (hD : 0<D) (hG : 0<G)
    (hδ : 0<δ) (hδ1 : δ<1) (hC : 0≤C) (hL : log (exp 1/δ)≤C^2) :
    confidenceRate n D G δ≤D*G*(C/sqrt n) := by
  have hl := (WorstCase.log_delta hδ hδ1).trans' (by norm_num : (0:ℝ)≤1)
  unfold confidenceRate
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sqrt_div hl]
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (sqrt_le_iff.mpr ⟨hC,hL⟩) (sqrt_nonneg _))

/-- The two confidence levels and the original median split, for an arbitrary
positive law of the constant step. The integer range is written in equivalent
root form (k^{3/4}\le\sqrt n). -/
theorem bounded_lower_at_k {n k : ℕ} (hk : 1≤k) (hkn : k≤n)
    (hsize : ((k:ℝ)^(1/4:ℝ))^3≤sqrt n) {D G : ℝ} (hD : 0<D) (hG : 0<G)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ η ∂ν,0<η) :
    ∃ (μ : Measure Obs), IsProbabilityMeasure μ ∧ IsMinOn (populationRisk μ (loss G)) (Icc 0 D) 0 ∧
      ∃ δ : ℝ, (δ=1/16 ∨ δ=(1/4:ℝ)^k/4) ∧
        δ<(ν.prod (iid μ n)).real
          {w | (1/64:ℝ)*(k:ℝ)^(1/4:ℝ)*confidenceRate n D G δ<boundedGap D G μ w} := by
  have hn : 0<n := by omega
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  let q := (k:ℝ)^(1/4:ℝ)
  let s := sqrt (n:ℝ)
  have hq : 0<q := rpow_pos_of_pos (by linarith) _
  have hq1 : 1≤q := one_le_rpow hk' (by norm_num)
  have hs : 0<s := sqrt_pos.mpr hn'
  have hq4 : q^4=k := fourth_power (by positivity)
  have hs2 : s^2=n := sq_sqrt hn'.le
  have hqs : q≤s := by
    have h : q≤q^3 := by nlinarith only [hq1,mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg q),sq_nonneg (q-1)]
    exact h.trans hsize
  let τ := D/(G*s*q)
  have hτ : 0<τ := by dsimp [τ];positivity
  let a := G*q/(2*s)
  have ha : 0<a := by dsimp [a];positivity
  have haG : a≤G := by
    dsimp [a];rw [div_le_iff₀ (by positivity : 0<2*s)]
    nlinarith only [mul_le_mul_of_nonneg_left hqs hG.le,mul_pos hG hs]
  have hτa : (n:ℝ)*τ*a=D/2 := by rw [←hs2];dsimp [τ,a];field_simp
  let B : Set ℝ := {η | η≤τ}
  have hB : MeasurableSet B := measurableSet_le measurable_id measurable_const
  have hzero : (0:ℝ)∈Icc 0 D := ⟨le_rfl,hD.le⟩
  by_cases hmed : (1/2:ℝ)≤ν.real B
  · let z₀ := atSlope a G ha.le hG haG
    let μ := Measure.dirac z₀
    let P := ν.prod (iid μ n)
    refine ⟨μ,inferInstanceAs (IsProbabilityMeasure (Measure.dirac z₀)),
      slope_min hzero (fun _ h ↦ h.1) a G ha.le hG haG,1/16,Or.inl rfl,?_⟩
    have hpos : ∀ᵐ w ∂P,0<w.1 := measurePreserving_fst.quasiMeasurePreserving.ae hν
    have hrate := rate_from_log (n:=n) hD hG (δ:=1/16) (C:=4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num;exact bounded_log_small)
    have hthreshold : (1/64:ℝ)*q*confidenceRate n D G (1/16)<a*D/2 := calc
      _ ≤ (1/64:ℝ)*q*(D*G*(4/s)) := mul_le_mul_of_nonneg_left hrate (by positivity)
      _ < a*D/2 := by dsimp [a];field_simp;nlinarith only [mul_pos (mul_pos hD hG) hq]
    have hdata := deterministic_observations (n:=n) ν z₀
    have hsub : ∀ᵐ w ∂P,w∈Prod.fst ⁻¹' B →
        w∈{w | (1/64:ℝ)*q*confidenceRate n D G (1/16)<boundedGap D G μ w} := by
      filter_upwards [hpos,hdata] with w hη hz hm
      have hlin (i : ℕ) (hi : i<n) : G*(read w.2 i:ℝ)=a := by
        rw [hz i hi];dsimp [z₀,atSlope];field_simp
      have hw := bounded_slow hD.le hη.le ha.le hlin
      have hsmall : w.1≤τ := hm
      have hcost : (n:ℝ)*w.1*a≤D/2 := calc
        _ ≤ (n:ℝ)*τ*a := by gcongr
        _ = D/2 := hτa
      have hlower : D/2≤boundedPath D G w.1 (read w.2) n := by linarith only [hw,hcost]
      have hg : boundedGap D G μ w=a*boundedPath D G w.1 (read w.2) n :=
        slope_excess hzero (fun _ h ↦ h.1) a G ha.le hG haG _
      exact hthreshold.trans_le (by rw [hg];nlinarith only [mul_le_mul_of_nonneg_left hlower ha.le])
    have hb := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
    change P.real (Prod.fst ⁻¹' B)≤P.real _ at hb
    rw [seed_event ν μ B hB] at hb
    exact (show (1/16:ℝ)<1/2 by norm_num).trans_le (hmed.trans hb)
  · let μ := biased
    let P := ν.prod (iid μ n)
    let δ := (1/4:ℝ)^k/4
    refine ⟨μ,inferInstanceAs (IsProbabilityMeasure biased),biased_min hzero (fun _ h ↦ h.1) hG.le,δ,Or.inr rfl,?_⟩
    have hpos : ∀ᵐ w ∂P,0<w.1 := measurePreserving_fst.quasiMeasurePreserving.ae hν
    have hδ : 0<δ := by dsimp [δ];positivity
    have hδ1 : δ<1 := by
      have hpow : (1/4:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp [δ];linarith
    have hlog : log (exp 1/δ)≤(3*q^2)^2 := by
      rw [show (3*q^2)^2=9*q^4 by ring,hq4]
      exact bounded_log_large hk
    have hrate := rate_from_log (n:=n) hD hG hδ hδ1 (C:=3*q^2) (by positivity) hlog
    have hthreshold : (1/64:ℝ)*q*confidenceRate n D G δ<D*G*q^3/(2*s) := calc
      _ ≤ (1/64:ℝ)*q*(D*G*((3*q^2)/s)) := mul_le_mul_of_nonneg_left hrate (by positivity)
      _ < _ := by field_simp;nlinarith only [mul_pos (mul_pos hD hG) (pow_pos hq 3)]
    have hcomp : (1/2:ℝ)<ν.real Bᶜ := by rw [probReal_compl_eq_one_sub hB];linarith only [lt_of_not_ge hmed]
    let C := adverseBlock n (n-k) k (by omega)
    have hmeasure : δ<P.real (Bᶜ ×ˢ C) := by
      change _ < (ν.prod (iid biased n)).real (Bᶜ ×ˢ adverseBlock n (n-k) k (by omega))
      rw [seeded_adverse]
      dsimp [δ]
      have hp : 0<(1/4:ℝ)^k := by positivity
      nlinarith only [mul_lt_mul_of_pos_right hcomp hp,hp]
    have hsub : ∀ᵐ w ∂P,w∈Bᶜ ×ˢ C →
        w∈{w | (1/64:ℝ)*q*confidenceRate n D G δ<boundedGap D G μ w} := by
      filter_upwards [hpos] with w hη hm
      have hbig : τ<w.1 := lt_of_not_ge hm.1
      have hneg (i : ℕ) (hi : i<k) : read w.2 (n-k+i)=minus := adverse_read hm.2 i hi
      have hw := bounded_suffix hD.le hG.le hη.le (n-k) k hneg
      rw [Nat.sub_add_cancel hkn] at hw
      have hcalc : (k:ℝ)*τ*G=D*q^3/s := by rw [←hq4];dsimp [τ];field_simp
      have hDcap : D*q^3/s≤D := by
        rw [div_le_iff₀ hs]
        exact mul_le_mul_of_nonneg_left hsize hD.le
      have hmotion : D*q^3/s≤(k:ℝ)*w.1*G := by rw [←hcalc];gcongr
      have hstate := (le_min hDcap hmotion).trans hw
      have hg : boundedGap D G μ w=G*boundedPath D G w.1 (read w.2) n/2 :=
        biased_excess hzero (fun _ h ↦ h.1) hG.le _
      exact hthreshold.trans_le (by
        rw [hg]
        calc
          _ = G*(D*q^3/s)/2 := by ring
          _ ≤ _ := by gcongr)
    exact hmeasure.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub))

end LastIterate.ConfidenceScalar
