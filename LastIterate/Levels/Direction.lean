module

public import LastIterate.Levels.Charge

/-! Geometric count, first part: a common sublevel projection converts
level witnesses to directional witnesses calibrated in sqrt(lag) units. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ}

theorem ProxObjective.exists_sublevel_projection (o : ProxObjective H F) (x : E) (c : ℝ)
    (hc : ∃ y∈H, F y≤c) : ∃ x₀∈H, F x₀≤c ∧ ∀ y∈H, F y≤c → ‖x-x₀‖≤‖x-y‖ := by
  obtain ⟨_,hl⟩ := o.lipschitz
  let K := {y | y∈H ∧ F y≤c}
  have hK : IsClosed K := hl.continuousOn.preimage_isClosed_of_isClosed o.closed isClosed_Iic
  have hne : K.Nonempty := by obtain ⟨y,hy,hv⟩ := hc;exact ⟨y,hy,hv⟩
  obtain ⟨x₀,hx₀,hd⟩ := hK.exists_infDist_eq_dist hne x
  refine ⟨x₀,hx₀.1,hx₀.2,?_⟩
  intro y hy hv
  simpa [dist_eq_norm,hd] using Metric.infDist_le_dist_of_mem (x := x) (s := K) (show y∈K from ⟨hy,hv⟩)

@[expose] noncomputable def supportDirection (g : E) : E := ‖g‖⁻¹ • g

/-- Properties used to count lags in one angular cell. -/
structure DirectionWitness (H : Set E) (F : E → ℝ) (Fstar η level z u S : ℝ)
    (j : ℕ) (x₀ y g : E) : Prop where
  y_mem : y∈H
  support : RelativeSupport H F y g
  norm_lower : z/sqrt j≤‖g‖
  norm_upper : ‖g‖≤1248*u/sqrt j
  norm_pos : 0<‖g‖
  direction_unit : ‖supportDirection g‖=1
  distance : ‖y-x₀‖≤4*S*η*sqrt j
  lower_value : Fstar+η*level ≤ F y
  upper_value : F y ≤ Fstar+η*(level+2+194688*u^2)
  forward : η*z^2*sqrt j/(20000*u) ≤ ⟪supportDirection g,y-x₀⟫

omit [ProperSpace E] in
theorem SteepWitness.direction_witness {Fstar η level z u S : ℝ} {j : ℕ}
    {q y g x x₀ : E} (hw : SteepWitness H F Fstar η level z (2*u) j q y g)
    (hη : 0<η) (hj : 0<j) (hz : 8≤z) (hu : 0<u)
    (hq : ‖x-q‖≤2*S*η*sqrt j) (hy : ‖y-x‖≤2*S*η*sqrt j)
    (hx₀ : x₀∈H) (hlevel : F x₀≤Fstar+η*(level+2)) (hproj : ‖x-x₀‖≤‖x-q‖) :
    DirectionWitness H F Fstar η level z u S j x₀ y g := by
  have hroot := sqrt_pos.mpr (Nat.cast_pos.mpr hj : 0<(j:ℝ))
  have hgn : 0<‖g‖ := (div_pos (by linarith) hroot).trans_le hw.norm_lower
  have hgu := hw.norm_upper
  have hgu' : ‖g‖≤1248*u/sqrt j := by convert hgu using 1;ring
  have hgi := (le_div_iff₀ hroot).mp hgu'
  have hlow := (le_div_iff₀ hη).mp hw.forecast_level.1
  have hhigh := (div_le_iff₀ hη).mp hw.forecast_level.2
  have hdrop := (le_div_iff₀ hη).mp hw.drop_lower
  have hdup := (div_le_iff₀ hη).mp hw.drop_upper
  have htest := hw.support x₀ hx₀
  have hrev : ⟪g,x₀-y⟫ = -⟪g,y-x₀⟫ := by rw [← inner_neg_right]; congr 1;abel
  rw [hrev] at htest
  have hzsq : 64≤z^2 := by nlinarith only [sq_nonneg (z-8),hz]
  have hinner : η*z^2/16 ≤ ⟪g,y-x₀⟫ := by
    nlinarith only [hlevel,hlow,hdrop,htest,mul_le_mul_of_nonneg_left hzsq hη.le,hη.le]
  refine ⟨hw.y_mem,hw.support,hw.norm_lower,hgu',hgn,?_,?_,?_,?_,?_⟩
  · simp [supportDirection,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hgn.le),hgn.ne']
  · linarith only [norm_sub_le_norm_sub_add_norm_sub y x x₀,hy,hproj,hq]
  · nlinarith only [hlow,hdrop,mul_nonneg hη.le (sq_nonneg z)]
  · nlinarith only [hhigh,hdup]
  · rw [supportDirection,real_inner_smul_left,← div_eq_inv_mul,div_le_div_iff₀ (by positivity) hgn]
    have h₁ := mul_le_mul_of_nonneg_left hgi (mul_nonneg hη.le (sq_nonneg z))
    have h₂ := mul_le_mul_of_nonneg_right hinner hu.le
    nlinarith only [h₁,h₂,mul_nonneg (mul_nonneg hη.le (sq_nonneg z)) hu.le]

omit [ProperSpace E] in
theorem supportDirection_expand {g : E} (hg : 0<‖g‖) : ‖g‖ • supportDirection g = g := by
  simp [supportDirection,smul_smul,hg.ne']

omit [ProperSpace E] in
/-- Two witnesses in the same sufficiently narrow angular cell cannot
occur at widely separated lag scales. Denominator-cleared form. -/
theorem DirectionWitness.scale_ratio {Fstar η level z u S : ℝ} {j J : ℕ} {x₀ y Y g G : E}
    (h : DirectionWitness H F Fstar η level z u S j x₀ y g)
    (H' : DirectionWitness H F Fstar η level z u S J x₀ Y G)
    (hη : 0<η) (hj : 0<j) (hz : 0<z) (hu : 0<u) (hs : 0<S)
    (hangle : ‖supportDirection G-supportDirection g‖≤z^2/(200000*u*S)) :
    z^3*sqrt J ≤ (40000*u*(2+194688*u^2+4992*u*S))*sqrt j := by
  let e := supportDirection g
  let E' := supportDirection G
  have hroot := sqrt_pos.mpr (Nat.cast_pos.mpr hj : 0<(j:ℝ))
  have hx := real_inner_le_norm (E'-e) (Y-x₀)
  rw [inner_sub_left] at hx
  have hE := mul_le_mul hangle H'.distance (norm_nonneg _) (by positivity)
  change ‖E'-e‖*‖Y-x₀‖ ≤ _ at hE
  have heq : z^2/(200000*u*S)*(4*S*η*sqrt J) = η*z^2*sqrt J/(50000*u) := by
    field_simp [hu.ne',hs.ne'];ring
  rw [heq] at hE
  have hf : η*z^2*sqrt J/(40000*u) ≤ ⟪e,Y-x₀⟫ := by
    have hh := H'.forward
    change η*z^2*sqrt J/(20000*u) ≤ ⟪E',Y-x₀⟫ at hh
    have hd := hx.trans hE
    field_simp [hu.ne'] at hh hd ⊢
    nlinarith only [hh,hd,mul_nonneg (mul_nonneg hη.le (sq_nonneg z)) (sqrt_nonneg J)]
  have hr : (z/sqrt j)*(η*z^2*sqrt J/(40000*u)) ≤ ⟪g,Y-x₀⟫ := by
    have hh := mul_le_mul h.norm_lower hf (by positivity) (norm_nonneg g)
    have hid : ‖g‖*⟪e,Y-x₀⟫ = ⟪g,Y-x₀⟫ := by
      rw [← real_inner_smul_left,supportDirection_expand h.norm_pos]
    exact hh.trans_eq hid
  have hback : ⟪g,y-x₀⟫ ≤ 4992*u*S*η := by
    have hb := (real_inner_le_norm g (y-x₀)).trans (mul_le_mul h.norm_upper h.distance (norm_nonneg _) (by positivity))
    refine hb.trans_eq ?_
    field_simp [hroot.ne'];ring
  have hsup := h.support Y H'.y_mem
  have he : ⟪g,Y-y⟫=⟪g,Y-x₀⟫-⟪g,y-x₀⟫ := by rw [← inner_sub_right];congr 1;abel
  rw [he] at hsup
  have bound : (z/sqrt j)*(η*z^2*sqrt J/(40000*u)) ≤ η*(2+194688*u^2+4992*u*S) := by
    nlinarith only [hr,hback,hsup,H'.upper_value,h.lower_value]
  have dd : (z/sqrt j)*(η*z^2*sqrt J/(40000*u)) =
      η*(z^3*sqrt J)/(40000*u*sqrt j) := by ring
  rw [dd,div_le_iff₀ (by positivity)] at bound
  apply le_of_mul_le_mul_left (a := η) _ hη
  nlinarith only [bound]

end LastIterate
