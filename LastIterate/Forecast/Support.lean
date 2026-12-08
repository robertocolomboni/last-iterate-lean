module

public import LastIterate.Tracking.Diss

/-! Support existence on the full constrained domain (including its boundary)
and slope propagation under population proximal steps. -/

public section
namespace LastIterate
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ}

namespace ProxObjective

/-- Obtain an actual bounded relative support at every feasible point by
compactness of gradients of the positive-time Moreau approximations.
No interior or full-dimensional-domain hypothesis. -/
theorem exists_support_of_lipschitz (o : ProxObjective H F) {G : NNReal}
    (hl : LipschitzOnWith G F H) {x : E} (hx : x ∈ H) :
    ∃ g, RelativeSupport H F x g ∧ ‖g‖ ≤ G := by
  let t := fun i : ℕ ↦ 1/((i:ℝ)+1)
  have ht (i) : 0 < t i := by dsimp [t]; positivity
  let q := fun i ↦ o.prox (t i) (ht i) x
  let g := fun i ↦ (t i)⁻¹ • (x-q i)
  have hq (i) : q i ∈ H := (o.prox_spec (ht i) x).1
  have hl' (a) (ha : a ∈ H) (b) (hb : b ∈ H) : |F a-F b| ≤ G*‖a-b‖ := by
    simpa only [dist_eq_norm,Real.norm_eq_abs] using hl.dist_le_mul _ ha _ hb
  have hdist (i) : ‖q i-x‖ ≤ t i*G :=
    o.feasibleOrbit_step_le (ht i) G.coe_nonneg hl' 0 ⟨x,hx⟩
  have hg (i) : ‖g i‖ ≤ G := by
    rw [show ‖g i‖ = (t i)⁻¹*‖q i-x‖ by
      dsimp [g]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (ht i).le),norm_sub_rev]]
    calc _ ≤ (t i)⁻¹*(t i*G) := mul_le_mul_of_nonneg_left (hdist i) (inv_nonneg.mpr (ht i).le)
         _ = _ := by field_simp [(ht i).ne']
  have hgb (i) : g i ∈ Metric.closedBall (0:E) G := by simpa using hg i
  obtain ⟨a,ha,φ,hφ,hlim⟩ := (isCompact_closedBall (0:E) (G:ℝ)).isSeqCompact.subseq_of_frequently_in
    (Filter.Frequently.of_forall hgb)
  have hts : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hqt : Tendsto q atTop (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun i ↦ norm_nonneg _) hdist
    simpa using hts.mul_const (G:ℝ)
  have hFq : Tendsto (F ∘ q) atTop (𝓝 (F x)) :=
    (hl.continuousOn x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hqt,Filter.Eventually.of_forall hq⟩)
  have haq := hqt.comp hφ.tendsto_atTop
  refine ⟨a,?_,?_⟩
  · intro v hv
    have hinner := hlim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v) |>.sub haq)
    apply le_of_tendsto ((hFq.comp hφ.tendsto_atTop).add hinner)
    exact Filter.Eventually.of_forall fun i ↦ o.prox_support (ht (φ i)) x v hv
  · simpa using ha

theorem exists_minimal_support (o : ProxObjective H F) {x : E} (hx : x ∈ H) :
    ∃ g, RelativeSupport H F x g ∧ supportSlope H F x = ‖g‖ := by
  obtain ⟨_,hl⟩ := o.lipschitz
  obtain ⟨g,hg,_⟩ := o.exists_support_of_lipschitz hl hx
  exact hg.slope_attained

theorem slope_prox_le (o : ProxObjective H F) {η : ℝ} (hη : 0 < η) {x : E} (hx : x ∈ H) :
    supportSlope H F (o.prox η hη x) ≤ supportSlope H F x := by
  obtain ⟨g,hg,hn⟩ := o.exists_minimal_support hx
  have h := o.proxDisplacement_le_of_support hη hx hg
  rw [o.proxDisplacement_eq hη] at h
  refine (o.prox_support hη x).slope_le.trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hη.le),hn]
  calc _ ≤ η⁻¹*(η*‖g‖) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hη.le)
       _ = _ := by field_simp

theorem orbit_slope_le (o : ProxObjective H F) {η : ℝ} (hη : 0 < η) {x : E} (hx : x ∈ H)
    (i : ℕ) : supportSlope H F (o.orbit η hη x i) ≤ supportSlope H F x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (o.slope_prox_le hη ((o.orbit_run hη hx i).feasible i le_rfl)).trans ih

theorem orbit_shift (o : ProxObjective H F) {η : ℝ} (hη : 0 < η) (x : E) (a b : ℕ) :
    o.orbit η hη (o.orbit η hη x a) b = o.orbit η hη x (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [orbit_succ,Nat.add_succ,orbit_succ,ih]

theorem value_sub_le_slope (o : ProxObjective H F) {x y : E} (hx : x ∈ H) (hy : y ∈ H) :
    F x-F y ≤ supportSlope H F x*‖x-y‖ := by
  obtain ⟨g,hg,hn⟩ := o.exists_minimal_support hx
  have hu := hg y hy
  have hb := real_inner_le_norm g (x-y)
  have he : ⟪g,y-x⟫ = -⟪g,x-y⟫ := by rw [← inner_neg_right]; congr 1; abel
  rw [he] at hu
  rw [hn]
  linarith only [hu,hb]

end ProxObjective
end LastIterate
