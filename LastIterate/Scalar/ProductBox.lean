module
public import LastIterate.Scalar.ProductCenter

/-! Add the scalar envelope bounds on one common sample space. The component
losses are centered before integration, with no marginal offset assumptions. -/
@[expose] public section
namespace LastIterate.Scalar.Product
open Set MeasureTheory ProbabilityTheory
variable {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {I : Fin d → Set ℝ} {f : Fin d → ℝ → Z → ℝ}

omit [IsProbabilityMeasure μ] in
theorem excess_split (r p : Box I) (h₀ : Integrable (total f (ambient r)) μ)
    (hi : ∀ j (v : I j), Integrable (centered f r j v) μ)
    (hp : ∀ j, IsMinOn (populationRisk μ (centered f r j)) (I j) (p j)) (x : Box I) :
    excessRisk (domain I) μ (total f) (ambient x) =
      ∑ j,excessRisk (I j) μ (centered f r j) (x j) := by
  have h (w : Box I) := risk_split f r w h₀ (fun j ↦ hi j (w j))
  have hmin : IsMinOn (populationRisk μ (total f)) (domain I) (ambient p) := by
    apply isMinOn_iff.mpr; intro y hy
    let w : Box I := fun j ↦ ⟨y j,hy j⟩
    change _ ≤ populationRisk μ (total f) (ambient w)
    rw [h p,h w]
    exact add_le_add_right (Finset.sum_le_sum (fun j _ ↦ isMinOn_iff.mp (hp j) _ (w j).2)) _
  simp only [excessRisk,optimalRisk_eq_of_min (show ambient p ∈ domain I from fun j ↦ (p j).2) hmin,
    fun j ↦ optimalRisk_eq_of_min (p j).2 (hp j),h x,h p,Finset.sum_sub_distrib]
  ring

variable {a b : Fin d → ℝ} {L : Fin d → Z → ℝ} {M η : ℝ}
local notation "Bxs" => Box (fun j ↦ Icc (a j) (b j))

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
theorem bounded_box (r : Bxs) (h₀ : Integrable (total f (ambient r)) μ)
    (hjoint : Measurable (fun q : Bxs × Z ↦ total f (ambient q.1) q.2))
    (hc : ∀ j z, ConvexOn ℝ (Icc (a j) (b j)) (fun v ↦ f j v z))
    (hl : ∀ j z, LipschitzOnWith (L j z).toNNReal (fun v ↦ f j v z) (Icc (a j) (b j)))
    (hL : ∀ j z,0≤L j z) (hm : ∀ j, Measurable (L j))
    (hi : Integrable (fun z ↦ ∑ j,L j z^2) μ) (hM : (∫ z,∑ j,L j z^2 ∂μ) ≤ M^2)
    (hη : 0<η) {n : ℕ} (hn : 0<n) (W : Fin (n+1) → Ω → Bxs)
    (hw : Measurable (W (Fin.last n))) (Y : Fin n → Ω → Z) (hy : ∀ i,Measurable (Y i))
    (hind : iIndepFun Y P) (hlaw : ∀ i,P.map (Y i)=μ)
    (hs : ∀ᵐ ω ∂P, ∀ (i : Fin n) j (u : Icc (a j) (b j)),
      2*η*(f j (W i.castSucc ω j) (Y i ω)-f j u (Y i ω)) ≤
        ((W i.castSucc ω j:ℝ)-u)^2-((W i.succ ω j:ℝ)-u)^2+η^2*L j (Y i ω)^2) :
    (∫ ω, excessRisk (domain (fun j ↦ Icc (a j) (b j))) μ (total f) (ambient (W (Fin.last n) ω)) ∂P)
      ≤ (∑ j,(b j-a j)^2)/(2*n*η)+5*η*M^2 := by
  classical
  have hsj (j : Fin d) : Integrable (fun z ↦ L j z^2) μ := by
    apply hi.mono' ((hm j).pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall; intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (L i z)) (Finset.mem_univ j)
  let l (j : Fin d) := component (μ:=μ) f r j hjoint (hc j) (hl j) (hL j) (hm j)
    ((memLp_two_iff_integrable_sq (hm j).aestronglyMeasurable).mpr (hsj j))
  have he j : ∃ p : Icc (a j) (b j), IsMinOn (populationRisk μ (centered f r j)) (Icc (a j) (b j)) p := by
    have hcont : ContinuousOn (populationRisk μ (centered f r j)) (Icc (a j) (b j)) :=
      continuousOn_iff_continuous_domRestrict.mpr (l j).risk_lipschitz.continuous
    obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(r j:ℝ),(r j).2⟩ hcont
    exact ⟨⟨p,hp⟩,hmin⟩
  choose p hp using he
  let g j (v : Icc (a j) (b j)) := excessRisk (Icc (a j) (b j)) μ (centered f r j) v
  have hwj j : Measurable (fun ω ↦ W (Fin.last n) ω j) := (measurable_pi_apply j).comp hw
  have hg j : Continuous (g j) := (l j).risk_lipschitz.continuous.sub continuous_const
  have hgi j : Integrable (fun ω ↦ g j (W (Fin.last n) ω j)) P := by
    obtain ⟨C,hC⟩ := compact_bound (hg j)
    exact test_int (hwj j) (hg j).measurable hC
  have hstep j := (l j).scalar_envelope hη (hp j) hn (fun i ω ↦ W i ω j) (hwj j) Y hy hind hlaw
    (hs.mono fun ω h i u ↦ by simpa [centered] using h i j u)
  have hsum (j : Fin d) : (∫ ω,g j (W (Fin.last n) ω j) ∂P) ≤
      (b j-a j)^2/(2*n*η)+5*η*(∫ z,L j z^2 ∂μ) := by
    apply (hstep j).trans
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (p j).2.2) (sub_nonneg.mpr (p j).2.1)]
  simp_rw [excess_split r p h₀ (fun j v ↦ (l j).integrable v) hp]
  change (∫ ω,∑ j,g j (W (Fin.last n) ω j) ∂P) ≤ _
  rw [integral_finsetSum _ (fun j _ ↦ hgi j)]
  refine (Finset.sum_le_sum (fun j _ ↦ hsum j)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    ← integral_finsetSum _ (fun j _ ↦ hsj j)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hM (by positivity)) _

end LastIterate.Scalar.Product
