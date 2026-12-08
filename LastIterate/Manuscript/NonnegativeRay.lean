module
public import LastIterate.Lower.SmallStep
import all LastIterate.Lower.SmallStep

/-! The nonnegative-noise witness in the revised proof of sharpness.
The adverse sample is a clipped affine loss on the actual half-line, not
an unbounded-below affine loss. The common-comparator (5) forces the
same adverse movement before the clipping point. -/
@[expose] public section
namespace LastIterate.SmallStep
open Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

def clippedLoss (G B v : ℝ) (z : Bool) : ℝ :=
  if z then G*v else G*max (B-v) 0

theorem clipped_nonnegative {G B v : ℝ} (hG : 0≤G) (hv : 0≤v) (z : Bool) :
    0≤clippedLoss G B v z := by
  cases z <;> simp only [clippedLoss,Bool.false_eq_true,↓reduceIte]
  · exact mul_nonneg hG (le_max_right ..)
  · exact mul_nonneg hG hv

theorem clipped_lip {G B : ℝ} (hG : 0≤G) (x y : ℝ) (z : Bool) :
    |clippedLoss G B x z-clippedLoss G B y z|≤G*‖x-y‖ := by
  cases z
  · simp only [clippedLoss,Bool.false_eq_true,↓reduceIte,←mul_sub,abs_mul,abs_of_nonneg hG,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ hG
    rcases le_total (B-x) 0 with hx|hx <;> rcases le_total (B-y) 0 with hy|hy
    · rw [max_eq_right hx,max_eq_right hy,sub_self,abs_zero]; exact abs_nonneg _
    · rw [max_eq_right hx,max_eq_left hy,zero_sub,abs_neg,abs_of_nonneg hy]
      linarith only [hx,le_abs_self (x-y)]
    · rw [max_eq_left hx,max_eq_right hy,sub_zero,abs_of_nonneg hx]
      linarith only [hy,neg_abs_le (x-y)]
    · rw [max_eq_left hx,max_eq_left hy,show B-x-(B-y)=-(x-y) by ring,abs_neg]
  · simp only [clippedLoss,↓reduceIte,←mul_sub,abs_mul,abs_of_nonneg hG,Real.norm_eq_abs]
    exact le_rfl

theorem clipped_convex {G B : ℝ} (hG : 0≤G) (z : Bool) :
    ConvexOn ℝ ray (fun v ↦ clippedLoss G B v z) := by
  refine ⟨convex_Ici _,?_⟩
  intro x _ y _ a b ha hb hab
  cases z
  · simp only [clippedLoss,Bool.false_eq_true,↓reduceIte,smul_eq_mul]
    have hm : max (B-(a*x+b*y)) 0≤a*max (B-x) 0+b*max (B-y) 0 := by
      apply max_le
      · rw [show B-(a*x+b*y)=a*(B-x)+b*(B-y) by
          nlinarith only [congrArg (fun q : ℝ ↦ q*B) hab]]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ha)
          (mul_le_mul_of_nonneg_left (le_max_left ..) hb)
      · exact add_nonneg (mul_nonneg ha (le_max_right ..)) (mul_nonneg hb (le_max_right ..))
    nlinarith only [mul_le_mul_of_nonneg_left hm hG]
  · simp only [clippedLoss,↓reduceIte,smul_eq_mul]
    exact le_of_eq (by ring)

theorem clipped_learning_problem {G B : ℝ} (hG : 0≤G) :
    PopulationLossOn ray coin (clippedLoss G B) G := by
  refine ⟨?_,clipped_convex hG,fun x _ y _ z ↦ clipped_lip hG x y z,?_⟩
  · change Measurable (fun q : ray × Bool ↦ if q.2 then G*(q.1:ℝ) else G*max (B-(q.1:ℝ)) 0)
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      (measurable_const.mul (measurable_subtype_coe.comp measurable_fst))
      (measurable_const.mul ((measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).max measurable_const))
  · exact ⟨0,le_rfl,Integrable.of_finite⟩

theorem clipped_risk (G B v : ℝ) : populationRisk coin (clippedLoss G B) v =
    (3:ℝ)/4*G*v+G*max (B-v) 0/4 := by
  rw [populationRisk,coin,integral_add_measure]
  · simp only [integral_smul_measure,integral_dirac,clippedLoss,Bool.false_eq_true,↓reduceIte,
      smul_eq_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/4),
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/4)]
    ring
  all_goals apply Integrable.smul_measure <;> simp

theorem clipped_risk_lower {G B : ℝ} (hG : 0≤G) (hB : 0≤B) (v : ℝ) :
    G*v/2≤populationRisk coin (clippedLoss G B) v-populationRisk coin (clippedLoss G B) 0 := by
  rw [clipped_risk,clipped_risk,sub_zero,max_eq_left hB]
  nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (B-v) (0:ℝ)) hG]

theorem clipped_minimum {G B : ℝ} (hG : 0≤G) (hB : 0≤B) :
    IsMinOn (populationRisk coin (clippedLoss G B)) ray 0 := by
  apply isMinOn_iff.mpr
  intro v hv
  linarith only [clipped_risk_lower hG hB v,div_nonneg (mul_nonneg hG hv) (by norm_num : (0:ℝ)≤2)]

theorem clipped_excess {G B : ℝ} (hG : 0≤G) (hB : 0≤B) {v : ℝ} (hv : v≤B) :
    excessRisk ray coin (clippedLoss G B) v=G*v/2 := by
  rw [excessRisk,optimalRisk_eq_of_min (show (0:ℝ)∈ray from le_rfl) (clipped_minimum hG hB),
    clipped_risk,clipped_risk,sub_zero,max_eq_left hB,max_eq_left (sub_nonneg.mpr hv)]
  ring

/-- Exact rearrangement of (5) in the revised fixed-step proof. Only the
two loss values at x and u need lie on the common affine branch. -/
theorem affine_displacement {f : ℝ → ℝ} {x y u g v η G : ℝ} (hη : 0<η)
    (he : y=x+η*v) (ha : f x-f u=g*(x-u))
    (hs : 2*η*(f x-f u)≤‖x-u‖^2-‖y-u‖^2+η^2*G^2) :
    (g+v)*(x-u)≤(η/2)*(G^2-v^2) := by
  rw [ha,he] at hs
  simp only [Real.norm_eq_abs,sq_abs] at hs
  apply (mul_le_mul_iff_of_pos_left (show 0<2*η by positivity)).mp
  nlinarith only [hs]

/-- Testing at u=B forces the adverse displacement before the clip. -/
theorem clipped_force {x y G B η : ℝ} (hη : 0<η) (hG : 0<G)
    (hgap : η*G<B-x) (hm : ‖y-x‖≤η*G)
    (hs : 2*η*(clippedLoss G B x false-clippedLoss G B B false)≤
      ‖x-B‖^2-‖y-B‖^2+η^2*G^2) : y=x+η*G := by
  let v := (y-x)/η
  have he : y=x+η*v := by dsimp [v]; field_simp; ring
  have hv : v≤G := by
    apply (div_le_iff₀ hη).mpr
    rw [mul_comm G η]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hm)
  have hx : x≤B := by linarith only [hgap,mul_pos hη hG]
  have ha : clippedLoss G B x false-clippedLoss G B B false=(-G)*(x-B) := by
    simp only [clippedLoss,Bool.false_eq_true,↓reduceIte,max_eq_left (sub_nonneg.mpr hx),
      sub_self,max_self,mul_zero,sub_zero]
    ring
  have hh := affine_displacement (f:=fun w ↦ clippedLoss G B w false) (u:=B) (g:=-G) (G:=G) hη he ha hs
  have hfact : (G-v)*(B-x)≤(G-v)*(η*(G+v)/2) := by nlinarith only [hh]
  have hnot : ¬v<G := by
    intro hlt
    have hb : 0<B-x-η*(G+v)/2 := by
      nlinarith only [hgap,mul_le_mul_of_nonneg_left hv hη.le]
    nlinarith only [hfact,mul_pos (sub_pos.mpr hlt) hb]
  rw [he,le_antisymm hv (le_of_not_gt hnot)]

noncomputable def clipPoint (n : ℕ) (η G : ℝ) := ((n:ℝ)+1)*η*G

/-- On the actual clipped-loss run every reached state is before B,
so the same path also satisfies the affine comparison inequalities.
This is just a useful proved transfer to the identical old scalar
two-witness calculation; no off-domain or unclipped loss is assumed. -/
theorem clipped_steps_to_signed {n : ℕ} {W : ℕ → ℝ} {z : ℕ → Bool} {η G : ℝ}
    (hη : 0<η) (hG : 0<G) (hw : ∀ i≤n,W i∈ray) (hinit : W 0=0)
    (hs : HasSteps ray W (fun t u ↦ clippedLoss G (clipPoint n η G) u (z t)) η G n) :
    HasSteps ray W (fun t u ↦ signedLoss G u (z t)) η G n := by
  let B := clipPoint n η G
  have hcap (i : ℕ) (hi : i≤n) : W i ≤ i*(η*G) := by
    have h := hs.from_start hη.le hG.le (fun j hj ↦ hw j hj.le) hi
    rw [hinit,sub_zero,Real.norm_eq_abs,abs_of_nonneg (hw i hi)] at h
    exact h
  have hB : 0≤B := by dsimp [B,clipPoint]; positivity
  intro i hi u hu
  cases hz : z i
  · have hi' : (i:ℝ)+1≤n := by exact_mod_cast hi
    have hgap : η*G<B-W i := by
      dsimp [B,clipPoint]; nlinarith only [hcap i hi.le,mul_pos hη hG,
        mul_le_mul_of_nonneg_right hi' (mul_nonneg hη.le hG.le)]
    have test := hs i hi B hB
    change 2*η*(clippedLoss G B (W i) (z i)-clippedLoss G B B (z i))≤
      ‖W i-B‖^2-‖W (i+1)-B‖^2+η^2*G^2 at test
    rw [hz] at test
    have hm := hs.motion hη.le hG.le hi (hw i hi.le)
    have hf := clipped_force hη hG hgap hm test
    change 2*η*(signedLoss G (W i) (z i)-signedLoss G u (z i))≤
      ‖W i-u‖^2-‖W (i+1)-u‖^2+η^2*G^2
    rw [hf]
    simp only [signedLoss,signedSlope,hz,Bool.false_eq_true,↓reduceIte,Real.norm_eq_abs,sq_abs]
    exact le_of_eq (by ring)
  · simpa only [clippedLoss,signedLoss,signedSlope,hz,↓reduceIte] using hs i hi u hu

noncomputable def Run.clippedToSigned {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {η G : ℝ} {z : ℕ → Ω → Bool}
    (r : Run P (fun i ω v ↦ clippedLoss G (clipPoint n η G) v (z i ω)) 0 η G n)
    (hη : 0<η) (hG : 0<G) :
    Run P (fun i ω v ↦ signedLoss G v (z i ω)) 0 η G n where
  W := r.W
  initial := r.initial
  terminal_measurable := r.terminal_measurable
  feasible := r.feasible
  steps := by
    filter_upwards [r.feasible,r.initial,r.steps] with ω hf hi hs
    exact clipped_steps_to_signed hη hG hf hi hs

theorem clipped_excess_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {η G : ℝ} {z : ℕ → Ω → Bool}
    (r : Run P (fun i ω v ↦ clippedLoss G (clipPoint n η G) v (z i ω)) 0 η G n)
    (hη : 0<η) (hG : 0<G) :
    (fun ω ↦ excessRisk ray coin (clippedLoss G (clipPoint n η G)) (r.W n ω)) =ᵐ[P]
      fun ω ↦ excessRisk ray coin (signedLoss G) (r.W n ω) := by
  filter_upwards [r.terminal_bounds hη.le hG.le] with ω hb
  rw [clipped_excess hG.le (by unfold clipPoint; positivity) (by
    unfold clipPoint
    nlinarith only [hb.2,mul_nonneg hη.le hG.le]),coin_excess hG.le]

/-- The two NONNEGATIVE witnesses, on the original half-line, retain both
the expected and quantile lower bounds for arbitrary one-step trajectories. -/
theorem sharp_clipped_embedded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {n : ℕ} {D G η δ : ℝ} {z : ℕ → Ω₁ → Bool} {e : E} (he : ‖e‖=1)
    (hn : 0<n) (hD : 0<D) (hG : 0<G) (hη : 0<η) (hδ : 0<δ) (hδ' : δ≤1/8)
    (slow : EmbeddedRun P₀ e (fun _ _ v ↦ slowSlope n D G η*v) D η G n)
    (noise : EmbeddedRun P₁ e (fun i ω v ↦ clippedLoss G (clipPoint n η G) v (z i ω)) 0 η G n)
    (hz : ∀ i<n,Measurable (z i)) (hi : iIndepFun (fun j : Fin n ↦ z j.val) P₁)
    (hlaw : ∀ i<n,P₁.map (z i)=coin) :
    let Y₀ := fun ω ↦ excessRisk (lineRay e) slowLaw (fun w ↦ slowLoss (slowSlope n D G η) ⟪e,w⟫) (slow.W n ω)
    let Y₁ := fun ω ↦ excessRisk (lineRay e) coin (fun w ↦ clippedLoss G (clipPoint n η G) ⟪e,w⟫) (noise.W n ω)
    (min (D*G) (D^2/(n*η))+η*G^2)/16≤max (∫ ω,Y₀ ω ∂P₀) (∫ ω,Y₁ ω ∂P₁) ∧
    (min (D*G) (D^2/(n*η))+η*G^2*min (n:ℝ) (Real.log (Real.exp 1/δ)))/40≤
      max (upperQuantile P₀ Y₀ δ) (upperQuantile P₁ Y₁ δ) := by
  dsimp only
  have h₀ := slow.excess_ae he slowLaw (slowLoss (slowSlope n D G η))
  have h₁ := (noise.excess_ae he coin (clippedLoss G (clipPoint n η G))).trans
    (clipped_excess_ae (noise.pull he) hη hG)
  rw [integral_congr_ae h₀,integral_congr_ae h₁,quantile_congr h₀,quantile_congr h₁]
  exact sharp_small hn hD hG hη hδ hδ' (slow.pull he) ((noise.pull he).clippedToSigned hη hG) hz hi hlaw

end LastIterate.SmallStep

