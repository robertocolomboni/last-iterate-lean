module
public import LastIterate.Cross.AnchorPath
public import LastIterate.Refined.EnvelopeUnits

/-! One dyadic motion estimate controls all contained suffixes down to half
the lag. At every such lag the envelope is approximated by the constrained
population forecast, by testing above and minimizing its support below. -/
@[expose] public section
namespace LastIterate.Refined
open Set Real MeasureTheory ProbabilityTheory Panel Cross Refinement
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ} {η : ℝ}

theorem motion_subwindow (o : ProxObjective H F) (hη : 0<η) (W : ℕ → Ω → H)
    {n j v : ℕ} (hj : 0<j) (hjv : j≤v) (hvn : v≤n) {M : ℝ} (w : Ω)
    (hm : panelMotion o η W (n-v) v w≤M) :
    panelMotion o η W (n-j) j w≤4*M := by
  obtain ⟨hr,hw⟩ := panelMotion_bounds o hη W (n-v) (by omega : 0<v) w hm
  have hd (i : ℕ) (hi : i≤j) : ‖(W (n-j+i) w:E)-W (n-v) w‖≤M := by
    have h := hw (v-j+i) (by omega)
    rwa [show n-v+(v-j+i)=n-j+i by omega] at h
  have h₀ : ‖(W (n-j) w:E)-W (n-v) w‖≤M := by simpa using hd 0 (Nat.zero_le j)
  have hw' : windowMotion W (n-j) j w≤2*M := by
    apply Finset.sup'_le
    intro i hi
    obtain hi' : i≤j := by simpa using hi
    have h := norm_sub_le_norm_sub_add_norm_sub (W (n-j+i) w:E) (W (n-v) w:E) (W (n-j) w:E)
    rw [norm_sub_rev (W (n-v) w:E) (W (n-j) w:E)] at h
    linarith only [h,hd i hi',h₀]
  have hjη : 0<(j:ℝ)*η := mul_pos (Nat.cast_pos.mpr hj) hη
  have hvη : 0<(v:ℝ)*η := mul_pos (Nat.cast_pos.mpr (hj.trans_le hjv)) hη
  have hmon := o.proxDisplacement_mono hjη (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjv) hη.le) (W (n-j) w)
  have hl := (o.proxDisplacement_lipschitz hvη).norm_sub_le (W (n-j) w:E) (W (n-v) w:E)
  rw [Real.norm_eq_abs,NNReal.coe_one,one_mul] at hl
  unfold panelMotion
  linarith only [hw',hmon,(le_abs_self _).trans hl,h₀,hr]

theorem dyadic_subwindow (o : ProxObjective H F) (hη : 0<η) (W : ℕ → Ω → H)
    {n j v : ℕ} (hj : 0<j) (hjv : j≤v) (hvj : v≤2*j) (hvn : v≤n) {K u : ℝ} (hK : 0≤K)
    (w : Ω) (hm : panelMotion o η W (n-v) v w≤K*η*sqrt (v*u)) :
    panelMotion o η W (n-j) j w≤(8*K)*η*sqrt (j*u) := by
  have hsr : sqrt (v:ℝ)≤2*sqrt j := by
    have h₁ := sq_sqrt (Nat.cast_nonneg v (α := ℝ))
    have h₂ := sq_sqrt (Nat.cast_nonneg j (α := ℝ))
    have h₃ : (v:ℝ)≤2*j := by exact_mod_cast hvj
    nlinarith only [h₁,h₂,h₃,sqrt_nonneg (j:ℝ),sqrt_nonneg (v:ℝ)]
  have h := motion_subwindow o hη W hj hjv hvn w hm
  rw [sqrt_mul (Nat.cast_nonneg v)] at h
  rw [sqrt_mul (Nat.cast_nonneg j)]
  have hh := mul_le_mul_of_nonneg_right hsr (show 0≤4*K*η*sqrt u by positivity)
  linarith only [hh,h]

/-- The quadratic test bounds do not assume differentiability and allow
the comparison point to lie on the boundary of H. -/
theorem envelope_sandwich (o : ProxObjective H F) {t : ℝ} (ht : 0<t) {q x : E} (hq : q∈H)
    {D S : ℝ} (hD : ‖x-q‖≤D) (hS : supportSlope H F q≤S) :
    F q - (S*D+t*S^2/2)≤moreau o t ht x ∧ moreau o t ht x≤F q+D^2/(2*t) := by
  let y := o.prox t ht x
  let R := ‖x-y‖
  have hs₀ : 0≤S := Metric.infDist_nonneg.trans hS
  have hr₀ : 0≤R := norm_nonneg _
  have hd₀ : 0≤D := (norm_nonneg _).trans hD
  have hv := o.value_sub_le_slope hq (o.prox_spec ht x).1
  have H := norm_sub_le_norm_sub_add_norm_sub q x y
  rw [norm_sub_rev q x] at H
  have hh := mul_le_mul hS (H.trans (add_le_add_left hD _)) (norm_nonneg _) hs₀
  have hquad : S*R≤R^2/(2*t)+t*S^2/2 := by
    apply (mul_le_mul_iff_of_pos_right (show 0<2*t by positivity)).mp
    field_simp [ht.ne']
    nlinarith only [sq_nonneg (R-t*S)]
  constructor
  · rw [moreau,o.proxDisplacement_eq ht]
    change F q-(S*D+t*S^2/2)≤F y+R^2/(2*t)
    change F q-F y≤_ at hv
    change _ ≤ S*(D+R) at hh
    linarith only [hh,hv,hquad]
  · exact (moreau_test o ht x hq).trans (add_le_add_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hD 2) (by positivity)) _)

end LastIterate.Refined
