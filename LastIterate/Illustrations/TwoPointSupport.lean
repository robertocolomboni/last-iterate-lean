module
public import LastIterate.Illustrations.TwoPoint
public import LastIterate.Panel.LocalPath

/-! Existence of the supporting slopes used by the two-point picture at a prescribed
feasible anchor. Includes G=0 and does not assume a bound on absolute losses. -/
public section
namespace LastIterate.Illustrations
open MeasureTheory Set LastIterate.Signs LastIterate.Panel
open scoped RealInnerProductSpace
theorem actual_anchor_slope {d : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} [CompactSpace H] {loss : RowVector d → Z → ℝ} {G : ℝ}
    (p : PopulationLossOn H μ loss G) (hG : 0≤G) (hH : Convex ℝ H) (a : H) :
    ∃ h : Z → RowVector d, Measurable h ∧ (∀ z,‖h z‖≤G) ∧
      ∀ z,RelativeSupport H (fun y ↦ loss y z) a (h z) := by
  rcases hG.eq_or_lt with rfl|hG
  · refine ⟨fun _ ↦ 0,measurable_const,by simp,?_⟩
    intro z w hw
    have he := p.sample_lipschitz _ a.2 _ hw z
    simpa using sub_nonpos.mp ((le_abs_self _).trans he |>.trans_eq (zero_mul _))
  let L (w : RowVector d) (z : Z) := loss w z/G
  have p' : PopulationLossOn H μ L 1 := by
    refine ⟨p.joint_measurable.div_const _,fun z ↦ ⟨hH,?_⟩,?_,⟨a,a.2,(p.integrable a.2).div_const _⟩⟩
    · intro x hx y hy v t hv ht hvt
      have hc := (p.sample_convex z).2 hx hy hv ht hvt
      change loss (v•x+t•y) z/G≤v*(loss x z/G)+t*(loss y z/G)
      calc _ ≤ (v*loss x z+t*loss y z)/G := (div_le_div_iff_of_pos_right hG).mpr hc
           _ = _ := by ring
    · intro x hx y hy z
      change |loss x z/G-loss y z/G|≤1*‖x-y‖
      rw [←sub_div,abs_div,abs_of_pos hG,one_mul,div_le_iff₀ hG,mul_comm]
      exact p.sample_lipschitz x hx y hy z
  obtain ⟨s,hs,hb,_⟩ := anchor_mean_plane p' a hH a
  refine ⟨fun z ↦ G • s z,hs.const_smul G,fun z ↦ ?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hG.le]
    exact mul_le_of_le_one_right hG.le (hb z).1
  · intro z w hw
    have h := (hb z).2 w hw
    change loss a z/G+⟪s z,w-(a:RowVector d)⟫≤loss w z/G at h
    rw [real_inner_smul_left]
    have h' := mul_le_mul_of_nonneg_right h hG.le
    rw [add_mul,div_mul_cancel₀ _ hG.ne',div_mul_cancel₀ _ hG.ne'] at h'
    linarith only [h']
theorem two_point_weighted_chord {d : ℕ} (a x u v : RowVector d) (θ : ℝ) :
    θ*(‖a-u‖^2-‖x-u‖^2)+(1-θ)*(‖a-v‖^2-‖x-v‖^2)=
      ‖x-a‖^2-2*⟪x-mix u v θ,x-a⟫ := by
  have hβ : ∑ i : Fin 2, ![θ,1-θ] i=1 := by simp [Fin.sum_univ_two]
  simpa [Fin.sum_univ_two,mix] using weighted_chord_identity x a ![u,v] ![θ,1-θ] hβ

/-- Physical squared-distance telescoping after using the actual one-step estimate at
both earlier comparators; no independence of the terminal weights is needed. -/
theorem two_point_suffix_chord {d n : ℕ} {H : Set (RowVector d)} {W : ℕ → RowVector d}
    {L : ℕ → RowVector d → ℝ} {η G : ℝ} (st : HasSteps H W L η G n)
    {u v : RowVector d} (hu : u∈H) (hv : v∈H) {θ : ℝ} (h0 : 0≤θ) (h1 : θ≤1)
    {s j : ℕ} (hdate : s+j≤n) :
    2*η*(∑ l ∈ Finset.range j,(L (s+l) (W (s+l))-θ*L (s+l) u-(1-θ)*L (s+l) v))≤
    ‖W (s+j)-W s‖^2-2*⟪W (s+j)-mix u v θ,W (s+j)-W s⟫+j*η^2*G^2 := by
  have hU := mul_le_mul_of_nonneg_left (st.telescope hu hdate) h0
  have hV := mul_le_mul_of_nonneg_left (st.telescope hv hdate) (sub_nonneg.mpr h1)
  have he := two_point_weighted_chord (W s) (W (s+j)) u v θ
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at hU hV ⊢
  linarith only [hU,hV,he]

end LastIterate.Illustrations
