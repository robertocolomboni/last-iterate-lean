module
public import LastIterate.Dimension.Calibration
public import LastIterate.Dimension.Slow

/-! Real unrestricted witnesses before the population supremum. -/
public section
namespace LastIterate.Dimension
open Set Real
open scoped InnerProductSpace
noncomputable section

theorem full_core {d n : ℕ} (hd : 0<d) (hn : 0<n) {η : ℝ} (hη : 0<η) :
    ∃ X : Example d n 1 1 η univ, η*height d n/800≤X.gap := by
  by_cases hs : d≤2 ∨ n<100
  · obtain ⟨X,hX⟩ := absolute_univ hd hn hη
    have ht : d≤2 ∨ (n:ℝ)<10000 := hs.imp_right (fun h ↦ by exact_mod_cast (show n<10000 by omega))
    have hh := height_small (by exact_mod_cast hn : (1:ℝ)≤n) ht
    exact ⟨X,by rw [hX]; linarith only [mul_le_mul_of_nonneg_left hh hη.le,hη]⟩
  push Not at hs
  let k := phasesFor d n
  obtain ⟨_,hk,hm,hkh⟩ := calibration (by omega : 3≤d) (by exact_mod_cast hs.2 : (100:ℝ)≤n)
  have hlen : steps k≤n := by exact_mod_cast hm
  let T := n-steps k
  have ht : T+steps k=n := Nat.sub_add_cancel hlen
  let A := (exists_axes hk).some
  let γ := delaySlope T η 1
  obtain ⟨hγ,hp,hb,hb'⟩ := delay_parameters T hη zero_lt_one
  have hd0 : ‖A.point 0 (-Axes.offset T η γ)‖≤1 := by
    apply (A.point_norm ..).trans
    rw [norm_zero,zero_add,abs_neg,abs_of_nonneg (show 0≤Axes.offset T η γ from hb)]
    exact hb'
  obtain ⟨X,hX⟩ := A.delay_example T hη zero_lt_one (le_refl 1) hγ hp convex_univ (fun _ _ ↦ trivial) hd0
  have hgap : η*height d n/800≤X.gap := by
    rw [hX]; linarith only [mul_le_mul_of_nonneg_left hkh hη.le]
  exact ht ▸ ⟨X,(congrArg (fun m : ℕ ↦ η*height d m/800) ht).le.trans hgap⟩

theorem full_unit {d n : ℕ} (hd : 0<d) (hn : 0<n) {η : ℝ} (hη : 0<η) :
    ∃ X : Example d n 1 1 η univ,
      (1/1600:ℝ)*(min 1 ((n:ℝ)*η)⁻¹+η*height d n)≤X.gap := by
  obtain ⟨A,hA⟩ := full_core hd hn hη
  obtain ⟨B,hB⟩ := slow_shift_univ hd hn hη
  have hb := (slow_floor hn hη).trans hB
  have hz : 0≤min 1 ((n:ℝ)*η)⁻¹ := le_min zero_le_one (by positivity)
  rcases le_total A.gap B.gap with h|h
  · exact ⟨B,by linarith only [hA.trans h,hb,hz]⟩
  · exact ⟨A,by linarith only [hA,hb.trans h,hz]⟩

theorem Example.univ_step {d n : ℕ} {D G η : ℝ} (X : Example d n D G η univ) (i : Fin n) :
    X.W (i.val+1)=X.W i.val-η • X.g (X.W i.val) := by
  have h := isMinOn_iff.mp (X.updates i) (X.W i.val-η • X.g (X.W i.val)) trivial
  simpa only [dist_self,dist_le_zero] using h

theorem rescale_univ {d n : ℕ} {D G η : ℝ} (hD : 0<D) (hG : 0<G)
    (X : Example d n 1 1 (η*G/D) univ) :
    ∃ Y : Example d n D G η univ,Y.gap=(D*G)*X.gap := by
  let F (x : Ambient d) := D⁻¹ • x
  let c := D*G
  have hc : 0<c := mul_pos hD hG
  have hcancel (x : Ambient d) : F (D • x)=x := by simp [F,smul_smul,hD.ne']
  have hdist (x y : Ambient d) : dist (F x) (F y)=D⁻¹*dist x y := by
    simp only [F,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD)]
  have hcD : c*D⁻¹=G := by dsimp [c]; field_simp
  have hupdate (i : Fin n) : D • X.W (i.val+1)=D • X.W i.val-η • (G • X.g (X.W i.val)) := by
    rw [X.univ_step i,smul_sub,smul_smul,smul_smul,show D*(η*G/D)=η*G by field_simp]
  let Y : Example d n D G η univ := {
    f := fun x ↦ c*X.f (F x)
    convex := by
      refine ⟨convex_univ,fun x _ y _ s t hs ht hst ↦ ?_⟩
      have h := X.convex.2 (mem_univ (F x)) (mem_univ (F y)) hs ht hst
      have hv : F (s • x+t • y)=s • F x+t • F y := by simp only [F,smul_add,smul_comm D⁻¹]
      change c*X.f (F (s • x+t • y))≤s*(c*X.f (F x))+t*(c*X.f (F y))
      rw [hv]; simp only [smul_eq_mul] at h; linarith only [mul_le_mul_of_nonneg_left h hc.le]
    lip := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x _ y _
      have h := X.lip.dist_le_mul _ (mem_univ (F x)) _ (mem_univ (F y))
      simp only [Real.toNNReal_one,NNReal.coe_one,one_mul,Real.dist_eq,hdist] at h
      rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hc,Real.coe_toNNReal _ hG.le]
      simpa only [← mul_assoc,hcD] using mul_le_mul_of_nonneg_left h hc.le
    g := fun x ↦ G • X.g (F x)
    measurable := X.measurable.comp (measurable_const_smul D⁻¹) |>.const_smul G
    unit := fun x _ ↦ by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hG]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (X.unit _ (mem_univ (F x))) hG.le
    supports := fun x _ y _ ↦ by
      have h := mul_le_mul_of_nonneg_left (X.supports (F x) trivial (F y) trivial) hc.le
      simpa only [F,← smul_sub,real_inner_smul_right,mul_add,← mul_assoc,hcD,real_inner_smul_left] using h
    minpoint := D • X.minpoint
    min_mem := trivial
    min_dist := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hD]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left X.min_dist hD.le
    minimizes := isMinOn_iff.mpr fun x _ ↦ by
      rw [hcancel]; exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp X.minimizes (F x) trivial) hc.le
    W := fun t ↦ D • X.W t
    init := by rw [X.init,smul_zero]
    feasible := fun _ _ ↦ trivial
    updates := fun i ↦ by rw [hcancel,hupdate]; exact proj_if_feasible _ }
  refine ⟨Y,?_⟩
  change c*X.f (F (D • X.W n))-c*X.f (F (D • X.minpoint))=c*(X.f (X.W n)-X.f X.minpoint)
  rw [hcancel,hcancel,mul_sub]

theorem full_witness {d n : ℕ} (hd : 0<d) (hn : 0<n) {D G η : ℝ} (hD : 0<D) (hG : 0<G) (hη : 0<η) :
    ∃ X : Example d n D G η univ,
      (1/1600:ℝ)*(min (D*G) (D^2/(n*η))+η*G^2*height d n)≤X.gap := by
  let θ := η*G/D
  have hθ : 0<θ := div_pos (mul_pos hη hG) hD
  obtain ⟨X,hX⟩ := full_unit hd hn hθ
  obtain ⟨Y,hY⟩ := rescale_univ hD hG X
  refine ⟨Y,hY.ge.trans' ?_⟩
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hp := mul_le_mul_of_nonneg_left hX (mul_pos hD hG).le
  have hmin : (D*G)*min 1 ((n:ℝ)*θ)⁻¹=min (D*G) (D^2/(n*η)) := by
    rw [mul_min_of_nonneg _ _ (mul_pos hD hG).le,mul_one]
    congr 1; dsimp [θ]; field_simp
  have heta : (D*G)*θ=η*G^2 := by dsimp [θ]; field_simp
  calc
    _ = (D*G)*((1/1600:ℝ)*(min 1 ((n:ℝ)*θ)⁻¹+θ*height d n)) := by rw [← hmin,← heta]; ring
    _ ≤ _ := hp

end
end LastIterate.Dimension
