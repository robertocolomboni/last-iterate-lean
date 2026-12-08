module
public import LastIterate.Applications.Truncated
public import LastIterate.Lower.SmallStep
import all LastIterate.Lower.SmallStep
/-! For affine observed losses a valid truncation is inactive. Unlike the
unrestricted one-step argument, no arbitrarily distant comparator can be
tested on the finite interval. We identify the actual constrained
minimizer and prove that its upper endpoint does not bind. -/
@[expose] public section
namespace LastIterate.SmallStep.TruncatedRay
open Set Real MeasureTheory ProbabilityTheory ClassicalSteps Applications
open scoped RealInnerProductSpace
variable {R g c x y η G : ℝ}
theorem trunc_eq_affine (hb : c≤g*y) : trunc (fun v : ℝ ↦ g*v) x g c y=g*y := by
  change max (g*x+⟪g,y-x⟫) c=g*y
  rw [Real.inner_apply,show g*x+g*(y-x)=g*y by ring,max_eq_left hb]
theorem floor_minimizer (hη : 0<η) (hy : y∈Icc 0 R) (hm : IsMinOn
    (fun v : ℝ ↦ trunc (fun u ↦ g*u) x g c v+‖v-x‖^2/(2*η)) (Icc 0 R) y)
    (hc : ∀ v∈Icc 0 R,c≤g*v) (hfit : max 0 (x-η*g)≤R) : y=max 0 (x-η*g) := by
  let a := x-η*g
  let z := max 0 a
  have hz : z∈Icc 0 R := ⟨le_max_left ..,hfit⟩
  have h := isMinOn_iff.mp hm z hz
  change trunc (fun u ↦ g*u) x g c y+‖y-x‖^2/(2*η)≤trunc (fun u ↦ g*u) x g c z+‖z-x‖^2/(2*η) at h
  rw [trunc_eq_affine (hc y hy),trunc_eq_affine (hc z hz)] at h
  simp only [Real.norm_eq_abs,sq_abs] at h
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0≤2*η)
  have hn : 2*η≠0 := by positivity
  simp only [add_mul,div_mul_cancel₀ _ hn] at h'
  have he : (y-a)^2≤(z-a)^2 := by dsimp only [a];nlinarith only [h']
  rcases le_total 0 a with ha|ha
  · rw [show z=a by exact max_eq_right ha,sub_self,zero_pow (by decide : 2≠0)] at he
    change y=max 0 a;rw [max_eq_right ha];nlinarith only [he,sq_nonneg (y-a)]
  · rw [show z=0 by exact max_eq_left ha] at he
    change y=max 0 a;rw [max_eq_left ha]
    nlinarith only [he,hy.1,mul_nonpos_of_nonneg_of_nonpos hy.1 ha,sq_nonneg y]

theorem floor_ray_step {u : ℝ} (hu : 0≤u) (hG : |g|≤G)
    (he : y=max 0 (x-η*g)) :
    2*η*(g*x-g*u)≤‖x-u‖^2-‖y-u‖^2+η^2*G^2 := by
  have hg2 : g^2≤G^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg g) hG 2
  have hs := mul_le_mul_of_nonneg_left hg2 (sq_nonneg η)
  rw [he];simp only [Real.norm_eq_abs,sq_abs]
  rcases le_total 0 (x-η*g) with h|h
  · rw [max_eq_right h];nlinarith only [hs]
  · rw [max_eq_left h];nlinarith only [hs,sq_nonneg (x-η*g),mul_nonpos_of_nonneg_of_nonpos hu h]

structure BoundedRun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℝ) (R x₀ η : ℝ) (n : ℕ) where
  W : ℕ → Ω → ℝ
  floorValue : ℕ → Ω → ℝ
  terminal_measurable : Measurable (W n)
  initial : ∀ᵐ w ∂P,W 0 w=x₀
  feasible : ∀ᵐ w ∂P,∀ i≤n,W i w∈Icc 0 R
  lower : ∀ᵐ w ∂P,∀ i<n,∀ v∈Icc 0 R,floorValue i w≤a i w*v
  minimizes : ∀ᵐ w ∂P,∀ i<n,IsMinOn (fun v : ℝ ↦ trunc (fun u ↦ a i w*u) (W i w)
    (a i w) (floorValue i w) v+‖v-W i w‖^2/(2*η)) (Icc 0 R) (W (i+1) w)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℝ} {x₀ : ℝ} {n : ℕ}
theorem bounded_steps (r : BoundedRun P a R x₀ η n) (hη : 0<η) (hg : ∀ i w,|a i w|≤G) :
    ∀ᵐ w ∂P,HasSteps (Icc 0 R) (fun i ↦ r.W i w) (fun i v ↦ a i w*v) η G n := by
  filter_upwards [r.feasible,r.lower,r.minimizes] with w hf hl hm;intro i hi u hu
  have hs : RelativeSupport (Icc 0 R) (fun v ↦ a i w*v) (r.W i w) (a i w) := by
    intro v _;rw [Real.inner_apply];linarith only [show a i w*r.W i w+(v-r.W i w)*a i w=a i w*v by ring]
  obtain ⟨hc,hb⟩ := trunc_sandwich (convex_Icc 0 R) (by simpa only [Real.norm_eq_abs] using hg i w) hs (hl i hi)
  exact one_step hη ⟨hf i hi.le,hf (i+1) hi,hc,hm i hi,hb⟩ hu

noncomputable def toRay (r : BoundedRun P a R x₀ η n) (hη : 0<η) (hg : ∀ i w,|a i w|≤G)
    (hfit : ∀ᵐ w ∂P,∀ i<n,max 0 (r.W i w-η*a i w)≤R) :
    Run P (fun i w v ↦ a i w*v) x₀ η G n where
  W := r.W
  terminal_measurable := r.terminal_measurable
  initial := r.initial
  feasible := r.feasible.mono fun w hw i hi ↦ by simpa only [ray,mem_Ici] using (hw i hi).1
  steps := by
    filter_upwards [hfit,r.feasible,r.lower,r.minimizes] with w hfit hf hl hm
    intro i hi u hu;exact floor_ray_step (by simpa only [ray,mem_Ici] using hu) (hg i w)
      (floor_minimizer hη (hf _ hi) (hm i hi) (hl i hi) (hfit i hi))

theorem slow_fits {D : ℝ} (r : BoundedRun P (fun _ _ ↦ slowSlope n D G η) D D η n)
    (hD : 0≤D) (hη : 0<η) (hG : 0≤G) :
    ∀ᵐ w ∂P,∀ i<n,max 0 (r.W i w-η*slowSlope n D G η)≤D := by
  have ha : 0≤slowSlope n D G η := le_min hG (div_nonneg hD (by positivity))
  filter_upwards [r.feasible] with w hf;intro i hi;exact max_le hD ((sub_le_self _ (mul_nonneg hη.le ha)).trans (hf i hi.le).2)
theorem coin_fits {z : ℕ → Ω → Bool} (r : BoundedRun P (fun i w ↦ signedSlope G (z i w)) (n*η*G) 0 η n)
    (hη : 0<η) (hG : 0≤G) : ∀ᵐ w ∂P,∀ i<n,max 0 (r.W i w-η*signedSlope G (z i w))≤n*η*G := by
  have hg i w : |signedSlope G (z i w)|≤G := by cases h : z i w <;> simp [signedSlope,abs_of_nonneg hG]
  filter_upwards [bounded_steps r hη hg,r.feasible,r.initial] with w hsteps hf hi
  intro i his
  have h := hsteps.from_start hη.le hG (fun t ht ↦ hf t ht.le) his.le
  rw [hi,sub_zero,Real.norm_eq_abs,abs_of_nonneg (hf i his.le).1] at h
  have ht : (i:ℝ)+1≤n := by exact_mod_cast his
  have hb := mul_le_mul_of_nonneg_right ht (mul_nonneg hη.le hG)
  exact max_le (by positivity) (by nlinarith only [h,hb,mul_le_mul_of_nonneg_left (abs_le.mp (hg i w)).1 hη.le])
end LastIterate.SmallStep.TruncatedRay
