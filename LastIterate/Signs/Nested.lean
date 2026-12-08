module

public import LastIterate.Signs.DateConstants
public import LastIterate.Signs.EffectiveDirections

/-! # Simultaneous signs for actual nested partial sums -/
public section
namespace LastIterate.Signs

universe u
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

private theorem all_good_of_null {Ω : Type*} {q r L N : ℕ} (d : SignDates L r) (hL : 2 ≤ L)
    (hN : d.date r ≤ N) (X : ℕ → Ω → RowVector q) (ω : Ω) (v : RowVector q) {b : ℝ}
    (hb : 0 ≤ b) (hzero : ∀ i : Fin N, ⟪v,X i.val ω⟫=0) :
    (d.goodDates X ω v b).card = r := by
  have hg : d.goodDates X ω v b = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply d.mem_goodDates.mpr
    rw [prefixValue,inner_sum]
    have he : (∑ j ∈ Finset.range (d.date (i.val+1)), ⟪v,X j ω⟫)=0 := Finset.sum_eq_zero
      (fun j hj ↦ hzero ⟨j,(Finset.mem_range.mp hj).trans_le ((d.date_mono hL i.isLt (le_refl _)).trans hN)⟩)
    rw [he]
    exact neg_nonpos.mpr hb
  simp [hg]

private lemma rescale_good {Ω : Type*} {q r L : ℕ} (d : SignDates L r) (X : ℕ → Ω → RowVector q)
    (ω : Ω) (v : RowVector q) {b : ℝ} (hb : 0 < b) :
    d.goodDates X ω (b⁻¹ • v) 1 = d.goodDates X ω v b := by
  ext i
  rw [d.mem_goodDates,d.mem_goodDates,real_inner_smul_left, ← div_eq_inv_mul, le_div_iff₀ hb]
  norm_num

/-- Finite-supply form of the paper's main sign assertion on its geometric
date grid. The numerical constants precede all laws, dimensions and dates.
All tested directions satisfy the ORIGINAL one-sided support threshold. -/
theorem sign_theorem_grid :
    ∃ c C α : ℝ, ∃ L : ℕ, 0 < c ∧ 0 < C ∧ 0 < α ∧ 8 ≤ L ∧
      ∀ {q r N : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {μ : Measure (RowVector q)} [IsProbabilityMeasure μ] {X : ℕ → Ω → RowVector q}
        (_ : iIndepFun (fun a : Fin N ↦ X a.val) P) (_ : ∀ a : Fin N, HasLaw (X a.val) μ P)
        (_ : Integrable id μ) (_ : (∫ x, x ∂μ)=0) (d : SignDates L r)
        (_ : d.date r ≤ N) (_ : C*((q:ℝ)+1) ≤ r),
        ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ Real.exp (-c*r) ∧
          ∀ ω ∉ B, ∀ v, projectionEssSup μ v < ⊤ →
            α*r ≤ ((d.goodDates X ω v (projectionEssSup μ v).toReal).card:ℝ) := by
  classical
  let p := (1/384:ℝ)
  have hp : 0 < p := by norm_num [p]
  obtain ⟨g,cR,CR,hg,hcR,_,hrow⟩ := sign_rows.{u} hp (by norm_num : (0:ℝ)<1/4)
  let C₀ := 1+3*Real.log 2
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  obtain ⟨L,hL,hLg,hLp,hLg₂⟩ := exists_separation_root (C₀ := C₀) hp hg
  obtain ⟨c,C,hc,hC,hscale⟩ := exists_date_sample_scale (CR := CR) hcR
  refine ⟨c,C,p/16,L,hc,hC,by positivity,hL,?_⟩
  intro q r N Ω mΩ P hP μ hμ X hI hl hi hmean d hN hr
  obtain ⟨hr8,hqr,hrowSize,hfailure⟩ := hscale hr
  have hL2 : 2 ≤ L := by omega
  let Y (i : Fin r) := d.blockValue X i.val
  have hY := d.independent_date_blocks hL2 hN hI hl
  have hYi := d.integrable_blockValue hL2 hN hl hi
  have hmass (j : Fin r) (v) : projectionMass P (Y j) v = projectedMoment μ v (d.len j) :=
    d.projectionMass_blockValue hL2 hN hI hl j v
  obtain ⟨B₁,hm₁,hp₁,hprod⟩ := sign_products hY hYi hqr
  let V := {v : RowVector q | (∀ᵐ x ∂μ, ⟪v,x⟫ ≤ 1) ∧ 1 ≤ projectedMoment μ v (d.len (middleIndex r))}
  let m := r-middleIndex r
  let W (j : Fin m) := Y (lateIndex r j)
  have hW : iIndepFun W P := hY.precomp (lateIndex_injective r)
  have hbig (v) (hv : v ∈ V) (i : Fin m) : 1 ≤ projectedMoment μ v (d.len (lateIndex r i)) := by
    have hm : middleIndex r ≤ (lateIndex r i).val := Nat.le_add_right .. 
    exact hv.2.trans (projectedMoment_mono hi hmean v (d.len_mono hL2 hm (lateIndex r i).isLt))
  have hpos (v) (hv : v ∈ V) (i : Fin m) : 0 < projectionMass P (W i) v :=
    (zero_lt_one.trans_le (hbig v hv i)).trans_eq (hmass (lateIndex r i) v).symm
  have hwin (v) (hv : v ∈ V) (i : Fin m) :
      p ≤ P.real {ω | 1/4*projectionMass P (W i) v ≤ ⟪v,W i ω⟫} :=
    d.blockValue_win hL2 hN hI hl hi hmean _ v hv.1 (hbig v hv i)
  obtain ⟨B₂,hm₂,hp₂,hrows⟩ := hrow hW (fun i ↦ hYi (lateIndex r i)) V hrowSize hpos hwin
  have hnull := null_directions_simultaneous hl hi
  obtain ⟨B₀,hs₀,hm₀,hp₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hnull)
  refine ⟨B₀ ∪ (B₁ ∪ B₂),hm₀.union (hm₁.union hm₂),?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    rw [measureReal_def, hp₀, ENNReal.toReal_zero,zero_add]
    exact (measureReal_union_le B₁ B₂).trans ((add_le_add hp₁ hp₂).trans hfailure)
  · intro ω hw v hfin
    have hω₁ : ω ∉ B₁ := fun h ↦ hw (Or.inr (Or.inl h))
    have hω₂ : ω ∉ B₂ := fun h ↦ hw (Or.inr (Or.inr h))
    have hnullω : ∀ w, projectedMoment μ w 1=0 → ∀ i : Fin N, ⟪w,X i.val ω⟫=0 := by
      by_contra h
      exact hw (Or.inl (hs₀ h))
    have htriv : p/16*r ≤ (r:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num [p])
    obtain ⟨b,hb,hb₀,hcap,hzero⟩ := finite_projection_support hi hmean v hfin
    rw [hb,EReal.toReal_coe]
    rcases eq_or_lt_of_le hb₀ with he | hbpos
    · rw [all_good_of_null d hL2 hN X ω v hb₀ (hnullω v (hzero he.symm))]
      exact htriv
    let w := b⁻¹ • v
    rw [← rescale_good d X ω v hbpos]
    change _ ≤ ((d.goodDates X ω w 1).card:ℝ)
    rcases eq_or_lt_of_le (projectedMoment_nonneg (μ := μ) w 1) with he | hpositive
    · rw [all_good_of_null d hL2 hN X ω w zero_le_one (hnullω w he.symm)]
      exact htriv
    have hcapw : ∀ᵐ x ∂μ, ⟪w,x⟫ ≤ 1 := by
      filter_upwards [hcap] with x hx
      change ⟪b⁻¹ • v,x⟫ ≤ 1
      rw [real_inner_smul_left,← div_eq_inv_mul,div_le_one hbpos]
      exact hx
    have hposw (i : Fin r) : 0 < projectionMass P (Y i) w := by
      rw [hmass]
      exact hpositive.trans_le (projectedMoment_mono hi hmean w (d.len_pos hL2 i.isLt))
    let u (i : Fin r) := projectionRatio P (Y i) w ω
    have hpot : (∑ i, Real.log (max 1 (u i))) ≤ C₀*r := hprod ω hω₁ w hposw
    have hu (i : Fin r) : |⟪w,d.blockValue X i.val ω⟫| = u i*projectedMoment μ w (d.len i) := by
      rw [← hmass]
      exact (div_mul_cancel₀ _ (hposw i).ne').symm
    by_cases hlarge : 1 ≤ projectedMoment μ w (d.len (middleIndex r))
    · let T : Finset (Fin m) := Finset.univ.filter (fun i ↦ g*projectionMass P (W i) w ≤ ⟪w,W i ω⟫)
      have hT := hrows ω hω₂ w ⟨hcapw,hlarge⟩
      have hs (i : Fin m) (hi : i ∈ T) :
          g*projectedMoment μ w (d.len (lateIndex r i)) ≤ ⟪w,d.blockValue X (lateIndex r i).val ω⟫ := by
        rw [← hmass]
        exact (Finset.mem_filter.mp hi).2
      have hg' := d.large_midpoint_count hL hi hmean w ω u hu hg.le hp.le hLg hLp hpot T hT hs
      linarith only [hg']
    · have hs := d.small_midpoint_count hL hi hmean w ω u hu hC₀ hLg₂ hpot hr8 (lt_of_not_ge hlarge)
      apply le_trans _ hs
      dsimp [p]; linarith only [Nat.cast_nonneg (α := ℝ) r]

end LastIterate.Signs
