module
public import LastIterate.Applications.ClassicalSteps
public import LastIterate.ProxExistence
/-! Truncated affine approximation and the exact capped stochastic Polyak
step; reduces quadratic minimization to the scalar displacement on g. -/
@[expose] public section
namespace LastIterate.Applications
open Set Real ClassicalSteps
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Set E} {x g : E} {G c η : ℝ} {f : E → ℝ}
noncomputable def trunc (f : E → ℝ) (x g : E) (c : ℝ) (v : E) := max (plane f x g v) c
theorem trunc_sandwich (hH : Convex ℝ H) (hg : ‖g‖≤G) (hs : RelativeSupport H f x g)
    (hc : ∀ v∈H,c≤f v) : ConvexOn ℝ H (trunc f x g c) ∧
    ∀ v∈H,f x-G*‖v-x‖≤trunc f x g c v ∧ trunc f x g c v≤f v := by
  refine ⟨(plane_convex hH).sup (convexOn_const _ hH),sandwich hg ?_⟩
  intro v hv;exact ⟨le_max_left ..,max_le (hs v hv) (hc v hv)⟩

private theorem scalar_cap {a c η b : ℝ} (hc : c≤a) (hη : 0<η) (hb : 0<b) (s : ℝ) :
    let k := min η ((a-c)/b)
    max (a-k*b) c+k^2*b/(2*η)≤max (a-s*b) c+s^2*b/(2*η) := by
  intro k; have hd : 0<2*η := by positivity
  have hr : 0≤(a-c)/b := div_nonneg (sub_nonneg.mpr hc) hb.le
  have he : (a-c)/b*b=a-c := div_mul_cancel₀ _ hb.ne'
  have hk : 0≤k := le_min hη.le hr
  have hkη : k≤η := min_le_left ..
  have hkc : k≤(a-c)/b := min_le_right ..
  rw [max_eq_left (show c≤a-k*b by linarith only [(le_div_iff₀ hb).mp hkc])]
  by_cases h : η≤(a-c)/b
  · have hke : k=η := min_eq_left h
    rw [hke]
    apply (mul_le_mul_iff_of_pos_right hd).mp
    simp only [add_mul,div_mul_cancel₀ _ hd.ne']
    nlinarith only [mul_nonneg (sq_nonneg (s-η)) hb.le,
      mul_le_mul_of_nonneg_right (le_max_left (a-s*b) c) hd.le]
  · have heq : k*b=a-c := by dsimp [k];rw [min_eq_right (le_of_not_ge h)];exact he
    by_cases hs : k≤s
    · apply add_le_add (by linarith only [heq,le_max_right (a-s*b) c])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hs 2) hb.le) hd.le
    · have hs' : s≤k := le_of_not_ge hs
      have hz : 0≤(k-s)*(2*η-k-s)*b := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs') (by linarith)) hb.le
      apply (mul_le_mul_iff_of_pos_right hd).mp
      simp only [add_mul,div_mul_cancel₀ _ hd.ne']
      nlinarith only [hz,mul_le_mul_of_nonneg_right (le_max_left (a-s*b) c) hd.le]

theorem truncated_minimum (hη : 0<η) (hc : c≤f x) (hg : g≠0) :
    let k := min η ((f x-c)/‖g‖^2)
    IsMinOn (fun v ↦ trunc f x g c v+‖v-x‖^2/(2*η)) univ (x-k•g) := by
  intro k; apply isMinOn_iff.mpr;intro v _
  let b := ‖g‖^2
  have hb : 0<b := sq_pos_of_pos (norm_pos_iff.mpr hg)
  let s := -⟪g,v-x⟫/b
  have hs : s*b = -⟪g,v-x⟫ := div_mul_cancel₀ _ hb.ne'
  have hsq : s^2*b≤‖v-x‖^2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g (v-x)) 2
    rw [sq_abs,mul_pow] at h₁
    have h₂ := congrArg (fun y : ℝ ↦ y^2) hs
    apply (mul_le_mul_iff_of_pos_right hb).mp
    change _ ≤ b*‖v-x‖^2 at h₁
    nlinarith only [h₁,h₂]
  have hk : 0≤k := le_min hη.le (div_nonneg (sub_nonneg.mpr hc) hb.le)
  have hd : x-k•g-x=-(k•g) := by abel
  change max (f x+⟪g,x-k•g-x⟫) c+‖x-k•g-x‖^2/(2*η)≤max (f x+⟪g,v-x⟫) c+‖v-x‖^2/(2*η)
  rw [hd,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_neg,norm_smul,
    norm_of_nonneg hk,mul_pow,←sub_eq_add_neg]
  have HH := scalar_cap hc hη hb s
  change max (f x-k*b) c+k^2*b/(2*η)≤_
  change _≤max (f x-s*b) c+s^2*b/(2*η) at HH
  rw [hs,sub_neg_eq_add] at HH
  exact HH.trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right hsq (by positivity : 0≤2*η)))

theorem truncated_feasible (hη : 0<η) (hc : c≤f x) (hg : g≠0)
    (hH : x-min η ((f x-c)/‖g‖^2)•g∈H) :
    IsExactProx H (trunc f x g c) η x (x-min η ((f x-c)/‖g‖^2)•g) :=
  ⟨hH,isMinOn_iff.mpr (fun v _ ↦ isMinOn_iff.mp (truncated_minimum hη hc hg) v (mem_univ _))⟩
theorem truncated_zero (hx : x∈H) (hη : 0<η) : IsExactProx H (trunc f x 0 c) η x x := by
  refine ⟨hx,isMinOn_iff.mpr ?_⟩; intro v _
  simpa [trunc,plane] using
    (le_add_of_nonneg_right (a:=max (f x) c) (by positivity : 0≤‖v-x‖^2/(2*η)))
end LastIterate.Applications
