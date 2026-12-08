module
public import LastIterate.Signs.Growth
public import LastIterate.Signs.Win

/-! The scalar growth lemma, all three clauses on one projected sequence.
The absolute means, law, observations and direction are shared
across all three clauses of the statement. -/
public section
namespace LastIterate.Manuscript
open MeasureTheory ProbabilityTheory Real Signs
open scoped BigOperators RealInnerProductSpace

theorem aux_sign_scalar {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hiid : iIndepFun X P) (hlaw : ∀ i,HasLaw (X i) μ P)
    (hi : Integrable id μ) (hc : (∫ x : E,x ∂μ)=0) (v : E) :
    let S (j : ℕ) (w : Ω) := ∑ i : Fin j,X i.val w
    let a (j : ℕ) := ∫ w,|⟪v,S j w⟫| ∂P
    Monotone a ∧
    (∀ m n : ℕ, 0<m → m≤n → a m≤8*sqrt ((m:ℝ)/n)*a n) ∧
    (∀ n : ℕ, projectionEssSup μ v=1 → 1≤a n →
      (1/384:ℝ)≤P.real {w | a n/4≤⟪v,S n w⟫}) := by
  intro S a
  let L := innerSL ℝ v
  let ν := μ.map L
  have hL : MeasurePreserving L μ ν := ⟨L.continuous.measurable,rfl⟩
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hI : Integrable id ν := (hL.integrable_comp aestronglyMeasurable_id).mp (L.integrable_comp hi)
  have hC : (∫ t : ℝ,t ∂ν)=0 := by
    rw [← hL.hasLaw.integral_eq]
    simpa only [id_eq,hc,map_zero] using L.integral_comp_comm hi
  have ha (j : ℕ) : a j=blockAbs ν j := by
    have hind := (hiid.precomp (Fin.val_injective (n:=j))).comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)
    have he := iid_abs_sum_fin_eq hind (fun i : Fin j ↦ hL.comp_hasLaw (hlaw i.val))
    simpa only [a,S,inner_sum,Function.comp_apply,L,innerSL_apply_apply] using he
  refine ⟨?_,?_,?_⟩
  · intro m n hmn
    rw [ha m,ha n]
    exact blockAbs_monotone ν hI hC hmn
  · intro m n hm hmn
    exact sign_growth_projection hiid hlaw hi hc v hm hmn
  · intro n hb hn
    exact sign_win_projection_fin (X:=fun i : Fin n ↦ X i.val)
      (hiid.precomp (Fin.val_injective (n:=n))) (fun i ↦ hlaw i.val) hi hc v hb hn

end LastIterate.Manuscript
