module
public import LastIterate.Panel.CommitChoice
public import LastIterate.Forecast.Support

/-! The forecast commitment lemma. The order of quantifiers puts the
past-measurable choice outside the terminal point, event and thresholds. -/
public section
namespace LastIterate.Panel.Commit
open Set Real NormedSpace MeasureTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {F : E → ℝ} {q x y : E} {η B h s : ℝ}

theorem separated_chord (o : ProxObjective H F) (hq : q∈H) (hy : y∈H)
    (hη : 0<η) (hB : 1≤B) (hh : 8*B^2≤h) (hs : 0<s)
    (hsl : supportSlope H F q ≤ B/s) (hm : ‖x-q‖ ≤ B*η*s)
    (hgap : F y ≤ F q-η*h/2) :
    η*h*s/(2*B) ≤ ‖q-y‖ ∧ q≠y ∧ x≠y ∧
    ‖normalize (x-y) - normalize (q-y)‖ ≤ 4*B^2/h := by
  have hb : 0<B := lt_of_lt_of_le zero_lt_one hB
  have hp : 0<h := (by positivity : 0<8*B^2).trans_le hh
  have hr : 0 < η*h*s/(2*B) := by positivity
  have hg := (o.value_sub_le_slope hq hy).trans (mul_le_mul_of_nonneg_right hsl (norm_nonneg _))
  have hl : η*h*s/(2*B) ≤ ‖q-y‖ := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh' : η*h/2 ≤ B*‖q-y‖/s := by
      rw [div_mul_eq_mul_div] at hg; linarith only [hg,hgap]
    nlinarith only [(le_div_iff₀ hs).mp hh']
  have hrad : B*η*s < η*h*s/(2*B) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have hstrong : 2*B^2 < h := lt_of_lt_of_le (by nlinarith [sq_pos_of_pos hb]) hh
    nlinarith only [mul_lt_mul_of_pos_right hstrong (mul_pos hη hs)]
  refine ⟨hl,sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le hl)),?_,?_⟩
  · intro he
    rw [he,norm_sub_rev] at hm; linarith
  · have hmove := unit_move (x-y) (q-y)
    rw [show x-y-(q-y)=x-q by abel] at hmove
    calc ‖normalize (x-y)-normalize (q-y)‖ ≤ 2*‖x-q‖/‖q-y‖ :=
           (le_div_iff₀ (hr.trans_le hl)).mpr (by linarith only [hmove])
         _ ≤ (2*(B*η*s))/(η*h*s/(2*B)) := div_le_div₀ (by positivity) (by linarith) hr hl
         _ = 4*B^2/h := by field_simp; ring

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {k m : ℕ}

/-- At one date use its sigma-field as the measurable space of Ω. The
event can be arbitrary: the estimate holds pointwise wherever its listed
conditions are satisfied. Lists are ordered families and may have repeats;
the second list can be empty. -/
theorem cross_commit {Ω : Type*} [MeasurableSpace Ω] (o : ProxObjective H F) (i₀ : Fin k)
    (q : Ω → E) (v : Ω → Fin k → E) (u : Ω → Fin m → E)
    (hq : Measurable q) (hv : Measurable v) (hu : Measurable u) :
    ∃ w' : Ω → E, Measurable w' ∧
      (∀ ω, w' ω ∈ convexHull ℝ (range (v ω))) ∧
      (∀ ω, (q ω,v ω,u ω) ∉ good → w' ω = v ω i₀) ∧
      ∀ ω (x : E) (J : ℕ) (B h η : ℝ), 0<J → 0<η → 1≤B → 8*B^2≤h →
      q ω∈H → (∀ i, v ω i ∈ H) → (∀ i, u ω i ∈ H) →
      supportSlope H F (q ω) ≤ B/sqrt J → ‖x-q ω‖ ≤ B*η*sqrt J →
      (∀ y∈convexHull ℝ (range (v ω)) ∪ range (u ω), F y ≤ F (q ω)-η*h/2) →
      score (convexHull ℝ (range (u ω))) x (w' ω) ≤
        sInf (score (convexHull ℝ (range (u ω))) x '' convexHull ℝ (range (v ω))) + 16*B^2/h := by
  obtain ⟨γ,hγ,hmin,hbad⟩ := weights_choice (E:=E) (m:=m) i₀
  let p (ω : Ω) : Data E k m := (q ω,v ω,u ω)
  have hp : Measurable p := hq.prodMk (hv.prodMk hu)
  let w' ω := bary (v ω) (γ (p ω))
  refine ⟨w',continuous_bary.measurable.comp (hv.prodMk (hγ.comp hp)),fun ω ↦ bary_mem (v ω) (γ (p ω)),?_,?_⟩
  · intro ω h
    change bary (v ω) (γ (p ω)) = _
    rw [hbad (p ω) h]; simp [bary,vertex,ite_smul]
  · intro ω x J B h η hJ hη hB hh hqH hvH huH hsl hm hgap
    let K := convexHull ℝ (range (v ω))
    let U := convexHull ℝ (range (u ω))
    have hs : 0<sqrt J := sqrt_pos.mpr (Nat.cast_pos.mpr hJ)
    have hb : 0<B := lt_of_lt_of_le zero_lt_one hB
    have hhpos : 0<h := (by positivity : 0<8*B^2).trans_le hh
    have hvsub : K ⊆ H := convexHull_min (by rintro _ ⟨i,rfl⟩; exact hvH i) o.convex.1
    have husub : U ⊆ {y ∈ H | F y ≤ F (q ω)-η*h/2} := convexHull_min
      (by rintro _ ⟨i,rfl⟩; exact ⟨huH i,hgap _ (Or.inr (mem_range_self i))⟩) (o.convex.convex_le _)
    have sep (y : E) (hy : y∈K ∪ U) := separated_chord o hqH
      (hy.elim (fun h ↦ hvsub h) (fun h ↦ (husub h).1)) hη hB hh hs hsl hm
      (hy.elim (fun h ↦ hgap _ (.inl h)) (fun h ↦ (husub h).2))
    have hK : K.Nonempty := ⟨_,bary_mem (v ω) (vertex i₀)⟩
    apply (sub_le_iff_le_add).mp (le_csInf (hK.image _) ?_)
    rintro _ ⟨w,hw,rfl⟩
    by_cases hn : 0<m
    · have hU : U.Nonempty := ⟨_,bary_mem (u ω) (vertex ⟨0,hn⟩)⟩
      have hg : p ω∈good := ⟨⟨hn,fun hc ↦ (sep _ (Or.inl hc)).2.1 rfl⟩,fun hc ↦ (sep _ (Or.inr hc)).2.1 rfl⟩
      have h₁ := score_move hU (sep _ (.inl (bary_mem (v ω) (γ (p ω))))).2.2.2
        (fun a ha ↦ (sep a (.inr ha)).2.2.2)
      have h₂ := hmin (p ω) hg _ hw
      have rev (y : E) (hy : y∈K ∪ U) :
          ‖normalize (q ω-y) - normalize (x-y)‖ ≤ 4*B^2/h := by
        rw [norm_sub_rev]; exact (sep y hy).2.2.2
      have h₃ := score_move hU (rev _ (.inl hw)) (fun a ha ↦ rev a (.inr ha))
      change score U x (w' ω) - 16*B^2/h ≤ score U x w
      change score U x (w' ω) ≤ score U (q ω) (w' ω) + _ at h₁
      change score U (q ω) (w' ω) ≤ score U (q ω) w at h₂
      rw [show 16*B^2/h = 4*(4*B^2/h) by ring]
      linarith only [h₁,h₂,h₃]
    · have hempty : range (u ω) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; rintro _ ⟨i,rfl⟩; exact hn (Nat.zero_lt_of_lt i.isLt)
      simp [score,hempty,div_nonneg (by positivity : 0≤16*B^2) hhpos.le]

end LastIterate.Panel.Commit
