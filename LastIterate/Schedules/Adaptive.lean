module
public import LastIterate.Schedules.Consequences
public import Mathlib.Probability.Moments.SubGaussian
import all LastIterate.Schedules.Walk
import all LastIterate.Schedules.Coupling
import all LastIterate.Lower.SmallStep
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Schedules.Adaptive
open Set Filter MeasureTheory ProbabilityTheory AffineTesting
open scoped BigOperators NNReal
variable {n : ℕ}
def increment (b : Bool) : ℤ := if b then 1 else -1
def prefixSum (z : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | t+1 => prefixSum z t+increment (z t)
noncomputable abbrev step (z : ℕ → Bool) (t : ℕ) : ℝ := if prefixSum z t=0 then 1 else 0
noncomputable abbrev W (x : ℝ) (z : ℕ → Bool) := walk 1 x (step z) z
noncomputable abbrev out (x : ℝ) (z : Fin n → Bool) := W x (readSign z) n
theorem prefix_congr {z w : ℕ → Bool} {t : ℕ} (h : ∀ i<t,z i=w i) : prefixSum z t=prefixSum w t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [prefixSum,prefixSum,ih (fun i hi ↦ h i (by omega)),h t (by omega)]
theorem predictable (t : ℕ) : ∃ f : (Fin t → Bool) → ℝ, Measurable f ∧
    ∀ z : ℕ → Bool, step z t=f (fun i ↦ z i.val) := by
  refine ⟨fun v ↦ step (readSign v) t,measurable_of_finite _,?_⟩
  intro z
  have h : prefixSum z t=prefixSum (readSign (fun i : Fin t ↦ z i.val)) t := prefix_congr (fun i hi ↦ by simp [readSign,hi])
  simp only [step,h]
theorem kick {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (z : ℕ → Bool) {t : ℕ} (h : prefixSum z t=0) :
    W x z (t+1) = if z t then 1 else 0 := by
  have hm := walk_mem hx (step z) z t
  change clip 1 (W x z t+step z t*Signs.sign (z t))=_
  simp only [step,h,↓reduceIte,one_mul]
  cases hb : z t <;> simp only [Signs.sign,Bool.false_eq_true,↓reduceIte,clip]
  · rw [max_eq_right (by linarith [hm.2] : W x z t + -1 ≤ 0)]; norm_num
  · rw [max_eq_left (by linarith [hm.1] : 0≤W x z t+1),min_eq_right (by linarith [hm.1])]
theorem hold {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (z : ℕ → Bool) {t : ℕ} (h : prefixSum z t≠0) :
    W x z (t+1)=W x z t := by
  change clip 1 (W x z t+step z t*Signs.sign (z t))=_
  simp only [step,h,↓reduceIte,zero_mul,add_zero]
  exact clip_id (walk_mem hx _ _ _)
theorem majority {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (z : ℕ → Bool) (t : ℕ) :
    (0<prefixSum z t → W x z t=1) ∧ (prefixSum z t<0 → W x z t=0) ∧
    (0<t → W x z t=0 ∨ W x z t=1) := by
  induction t with
  | zero => simp [prefixSum]
  | succ t ih =>
    by_cases h : prefixSum z t=0
    · rw [kick hx z h,prefixSum,h,zero_add]
      cases z t <;> norm_num [increment]
    · rw [hold hx z h,prefixSum]
      rcases lt_or_gt_of_ne h with hneg|hpos
      · rw [ih.2.1 hneg]; cases hb : z t <;> simp [increment] <;> omega
      · rw [ih.1 hpos]; cases hb : z t <;> simp [increment] <;> omega

theorem prefix_as_sum (z : Fin n → Bool) : (prefixSum (readSign z) n:ℝ) = ∑ i,Signs.sign (z i) := by
  have hs (w : ℕ → Bool) (t : ℕ) : (prefixSum w t:ℝ)=∑ i ∈ Finset.range t,Signs.sign (w i) := by
    induction t with
    | zero => simp [prefixSum]
    | succ t ih =>
      rw [prefixSum,Int.cast_add,ih,Finset.sum_range_succ]; congr 1
      cases w t <;> norm_num [increment,Signs.sign]
  rw [hs,← Fin.sum_univ_eq_sum_range (fun i ↦ Signs.sign (readSign z i))]
  simp [readSign]
noncomputable abbrev oriented (r : Bias) (b : Bool) := if 0≤r.val then Signs.sign b else -Signs.sign b
theorem oriented_mean (r : Bias) : (∫ b,oriented r b ∂signLaw r) = -|r.val| := by
  by_cases h : 0≤r.val
  · simp [oriented,h,sign_mean,abs_of_nonneg h]
  · simp [oriented,h,sign_mean,integral_neg,abs_of_neg (lt_of_not_ge h)]
theorem majority_hoeffding (n : ℕ) (hn : 0<n) (r : Bias) :
    (iid r n).real {z | 0≤∑ i,oriented r (z i)} ≤ Real.exp (-(n:ℝ)*r.val^2/2) := by
  let P := iid r n
  let F (i : Fin n) (z : Fin n → Bool) := oriented r (z i)
  let Y (i : Fin n) (z : Fin n → Bool) := F i z+|r.val|
  have hi : iIndepFun Y P := iIndepFun_pi (μ:=fun _ : Fin n ↦ signLaw r)
    (X:=fun _ b ↦ oriented r b+|r.val|) (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have hsub (i : Fin n) : HasSubgaussianMGF (Y i) 1 P := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ:=P) (X:=F i) (measurable_of_finite _).aemeasurable
      (a:=(-1:ℝ)) (b:=1) (ae_of_all _ fun z ↦ by
        unfold F oriented; split <;> cases z i <;> norm_num [Signs.sign])
    have he : (∫ z,F i z ∂P) = -|r.val| := (integral_push
      (measurePreserving_eval (fun _ : Fin n ↦ signLaw r) i) (oriented r) (measurable_of_finite _)).trans (oriented_mean r)
    have hu : (‖(1:ℝ)-(-1)‖₊/2)^2 = 1 := by apply NNReal.eq; norm_num
    rw [hu,he] at h; simpa only [sub_neg_eq_add] using h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s:=Finset.univ) hi (fun i _ ↦ hsub i)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (abs_nonneg r.val))
  have he : {z | (n:ℝ)*|r.val|≤∑ i,Y i z} = {z | 0≤∑ i,oriented r (z i)} := by
    ext z; simp [Y,F,Finset.sum_add_distrib]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,NNReal.coe_natCast] at h
  apply h.trans_eq; congr 1
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  rw [mul_pow,sq_abs]; field_simp

noncomputable abbrev gap (r : Bias) (x : ℝ) (z : Fin n → Bool) :=
  excessRisk (Icc 0 1) (signLaw r) (sampleLoss 1) (out x z)
theorem endpoint_cost (hn : 0<n) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (r : Bias) (z : Fin n → Bool) :
    gap r x z = 0 ∨ gap r x z = |r.val| := by
  have he := (majority hx (readSign z) n).2.2 hn
  change out x z=0 ∨ out x z=1 at he
  rw [gap,excess_eq zero_le_one zero_le_one]
  rcases he with he|he <;> rw [he] <;> split <;> rename_i h <;>
    simp [abs_of_nonneg,abs_of_neg,h,lt_of_not_ge]
theorem wrong_endpoint (hn : 0<n) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (r : Bias) :
    (iid r n).real {z | 0<gap r x z} ≤ Real.exp (-(n:ℝ)*r.val^2/2) := by
  apply (measureReal_mono (μ:=iid r n) _ (measure_ne_top _ _)).trans (majority_hoeffding n hn r)
  intro z hz
  change 0<gap r x z at hz
  change 0≤∑ i,oriented r (z i)
  rw [gap,excess_eq zero_le_one zero_le_one] at hz
  by_cases h : 0≤r.val
  · simp only [oriented,h,↓reduceIte,← prefix_as_sum]
    norm_cast
    by_contra! hsum
    have ho : out x z=0 := (majority hx _ _).2.1 hsum
    simp [h,ho] at hz
  · simp only [oriented,h,↓reduceIte,Finset.sum_neg_distrib,← prefix_as_sum,neg_nonneg]
    norm_cast
    by_contra! hsum
    have ho : out x z=1 := (majority hx _ _).1 hsum
    simp [h,ho] at hz

/-- The *same* W, with no δ argument, meets the PAC inequality for each δ. -/
theorem simultaneous (hn : 0<n) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (r : Bias) {δ : ℝ} (hd : 0<δ) (_hd' : δ≤1) :
    (iid r n).real {z | Real.sqrt (2*Real.log (1/δ)/n)<gap r x z} ≤ δ := by
  let a := Real.sqrt (2*Real.log (1/δ)/n)
  have ha : 0≤a := Real.sqrt_nonneg _
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  by_cases hr : |r.val|≤a
  · have he : {z : Fin n → Bool | a < gap r x z}=∅ := eq_empty_iff_forall_notMem.mpr (fun z hz ↦ by
      have ht : gap r x z≤a := (endpoint_cost hn hx r z).elim (fun he ↦ he ▸ ha) (fun he ↦ he ▸ hr)
      exact (not_lt_of_ge ht) hz)
    change (iid r n).real {z | a < gap r x z}≤δ
    rw [he,measureReal_empty]; exact hd.le
  · have hsub : {z : Fin n → Bool | a<gap r x z} ⊆ {z | 0<gap r x z} := fun _ hz ↦ ha.trans_lt hz
    apply (measureReal_mono (μ:=iid r n) hsub (measure_ne_top _ _)).trans ((wrong_endpoint hn hx r).trans ?_)
    rw [← Real.exp_log hd,Real.exp_le_exp]
    have hs := (Real.sqrt_lt' (abs_pos.mpr (by intro he; simp [he,ha] at hr))).mp (lt_of_not_ge hr)
    rw [sq_abs,div_lt_iff₀ hn',one_div,Real.log_inv] at hs
    linarith only [hs]

theorem quantile_upper (hn : 0<n) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (r : Bias) {δ : ℝ} (hd : 0<δ) (hd' : δ≤1) :
    SmallStep.upperQuantile (iid r n) (gap r x) δ ≤ Real.sqrt (2*Real.log (1/δ)/n) := by
  unfold SmallStep.upperQuantile
  apply csInf_le
  · exact ⟨0,fun _ hy ↦ hy.1⟩
  refine ⟨Real.sqrt_nonneg _,?_⟩
  let a := Real.sqrt (2*Real.log (1/δ)/n)
  change 1-δ ≤ (iid r n).real {z | gap r x z≤a}
  have he : {z : Fin n → Bool | a<gap r x z} = {z | gap r x z≤a}ᶜ := by ext; simp
  have h := simultaneous hn hx r hd hd'
  change (iid r n).real {z | a<gap r x z} ≤δ at h
  rw [he,probReal_compl_eq_one_sub (Set.to_countable _).measurableSet] at h
  linarith
end LastIterate.Schedules.Adaptive
