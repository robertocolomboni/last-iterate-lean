module
public import LastIterate.Scalar.Expected

/-! Component offsets in a separable loss can cancel. Joint measurability
and integrability of each *uncentred* summand are NOT assumptions. Obtain
the measurable centered slice by varying one coordinate of the true loss. -/
@[expose] public section
namespace LastIterate.Scalar.Product
open Set MeasureTheory
variable {d : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
variable {I : Fin d → Set ℝ} (f : Fin d → ℝ → Z → ℝ)

abbrev Box (I : Fin d → Set ℝ) := (j : Fin d) → I j
def domain (I : Fin d → Set ℝ) := {x : Fin d → ℝ | ∀ j,x j∈I j}
def ambient (x : Box I) : Fin d → ℝ := fun j ↦ x j
noncomputable def total (x : Fin d → ℝ) (z : Z) := ∑ j,f j (x j) z
noncomputable def centered (r : Box I) (j : Fin d) (v : ℝ) (z : Z) := f j v z-f j (r j) z

omit [MeasurableSpace Z] in
theorem update_slice (r : Box I) (j : Fin d) (v : I j) (z : Z) :
    total f (ambient (Function.update r j v)) z-total f (ambient r) z=centered f r j v z := by
  classical
  unfold total
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single j ?_ ?_).trans ?_
  · intro i _ hi; simp [ambient,Function.update_of_ne hi]
  · simp
  · simp [ambient,centered]

theorem centered_meas (r : Box I) (j : Fin d)
    (h : Measurable (fun q : Box I × Z ↦ total f (ambient q.1) q.2)) :
    Measurable (fun q : I j × Z ↦ centered f r j q.1 q.2) := by
  have hu : Measurable (fun v : I j ↦ Function.update r j v) := by
    apply Measurable.of_eval; intro i
    by_cases hi : i=j
    · subst i; simp only [Function.update_self]; exact measurable_id
    · simp only [Function.update_of_ne hi]; exact measurable_const
  have h₁ : Measurable (fun q : I j × Z ↦ total f (ambient (Function.update r j q.1)) q.2) :=
    h.comp ((hu.comp measurable_fst).prodMk measurable_snd)
  have h₂ : Measurable (fun q : I j × Z ↦ total f (ambient r) q.2) :=
    h.comp (measurable_const.prodMk measurable_snd)
  convert h₁.sub h₂ using 1
  funext q; exact (update_slice f r j q.1 q.2).symm

omit [MeasurableSpace Z] in
theorem loss_split (r x : Box I) (z : Z) :
    total f (ambient x) z=total f (ambient r) z+∑ j,centered f r j (x j) z := by
  simp [total,centered,ambient,Finset.sum_sub_distrib]

omit [IsProbabilityMeasure μ] in
theorem risk_split (r x : Box I) (h₀ : Integrable (total f (ambient r)) μ)
    (h : ∀ j, Integrable (centered f r j (x j)) μ) :
    populationRisk μ (total f) (ambient x) = populationRisk μ (total f) (ambient r)+
      ∑ j,populationRisk μ (centered f r j) (x j) := by
  change (∫ z,total f (ambient x) z ∂μ) = (∫ z,total f (ambient r) z ∂μ) + _
  simp_rw [loss_split f r x]
  rw [integral_add h₀ (integrable_finsetSum _ (fun j _ ↦ h j)),integral_finsetSum _ (fun j _ ↦ h j)]
  rfl

variable {a b : Fin d → ℝ} {L : Fin d → Z → ℝ}
omit [IsProbabilityMeasure μ] in
theorem component (r : Box (fun j ↦ Icc (a j) (b j))) (j : Fin d)
    (h : Measurable (fun q : Box (fun i ↦ Icc (a i) (b i)) × Z ↦ total f (ambient q.1) q.2))
    (hc : ∀ z, ConvexOn ℝ (Icc (a j) (b j)) (fun x ↦ f j x z))
    (hl : ∀ z, LipschitzOnWith (L j z).toNNReal (fun x ↦ f j x z) (Icc (a j) (b j)))
    (hL : ∀ z,0≤L j z) (hm : Measurable (L j)) (h2 : MemLp (L j) 2 μ) :
    MomentLoss (a j) (b j) μ (centered f r j) (L j) := by
  refine ⟨centered_meas f r j h,?_,?_,hL,hm,h2,?_⟩
  · intro z; refine ⟨(hc z).1,?_⟩; intro x hx y hy s t hs ht he
    have hv := (hc z).2 hx hy hs ht he
    simp only [smul_eq_mul,centered] at hv ⊢
    nlinarith only [hv,congrArg (fun w : ℝ ↦ w*f j (r j) z) he]
  · intro z; apply lipschitzOnWith_iff_dist_le_mul.mpr; intro v hv w hw
    simpa [centered,Real.dist_eq] using (hl z).dist_le_mul _ hv _ hw
  · refine ⟨r j,(r j).2,?_⟩
    rw [show centered f r j (r j) = fun _ ↦ (0:ℝ) by funext z; simp [centered]]
    exact integrable_zero ..

end LastIterate.Scalar.Product
