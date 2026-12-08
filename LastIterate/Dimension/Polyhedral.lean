module
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite maxima of affine functions; a single Borel supporting selector
realizes any consistently prescribed finite list of active slopes. -/
public section
namespace LastIterate.Dimension
open Set MeasureTheory Real
open scoped BigOperators InnerProductSpace
variable {I E : Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] noncomputable def score (v : I → E) (c : I → ℝ) (i : I) (x : E) := ⟪v i,x⟫_ℝ+c i
@[expose] noncomputable def poly (v : I → E) (c : I → ℝ) (x : E) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ score v c i x)

theorem score_le (v : I → E) (c : I → ℝ) (i : I) (x : E) : score v c i x≤poly v c x :=
  Finset.le_sup' (fun j ↦ score v c j x) (Finset.mem_univ i)
theorem poly_le (v : I → E) (c : I → ℝ) (x : E) {r : ℝ} (h : ∀ i,score v c i x≤r) : poly v c x≤r :=
  Finset.sup'_le _ _ (fun i _ ↦ h i)
theorem poly_attained (v : I → E) (c : I → ℝ) (x : E) : ∃ i,poly v c x=score v c i x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ score v c i x)
  exact ⟨i,hi⟩
theorem poly_convex (v : I → E) (c : I → ℝ) : ConvexOn ℝ Set.univ (poly v c) := by
  refine ⟨convex_univ,?_⟩
  ·
    intro x _ y _ a b ha hb hab
    apply poly_le
    intro i
    simp only [score,inner_add_right,real_inner_smul_right,smul_eq_mul]
    have hx := mul_le_mul_of_nonneg_left (score_le v c i x) ha
    have hy := mul_le_mul_of_nonneg_left (score_le v c i y) hb
    unfold score at hx hy
    nlinarith only [hx,hy,congrArg (fun t : ℝ ↦ t*c i) hab]

theorem poly_lip (v : I → E) (c : I → ℝ) (hv : ∀ i,‖v i‖≤1) : LipschitzWith 1 (poly v c) := by
  have h (x y : E) : poly v c x-poly v c y≤dist x y := by
    obtain ⟨i,hi⟩ := poly_attained v c x
    have hdist := (real_inner_le_norm (v i) (x-y)).trans (mul_le_of_le_one_left (norm_nonneg _) (hv i))
    rw [inner_sub_right] at hdist
    rw [hi,dist_eq_norm]
    have hb := score_le v c i y
    unfold score at hb ⊢
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  exact ⟨by linarith only [h y x,dist_comm x y],h x y⟩

theorem poly_support (v : I → E) (c : I → ℝ) {x : E} {i : I} (h : poly v c x=score v c i x) (y : E) :
    poly v c x+⟪v i,y-x⟫_ℝ≤poly v c y := by
  rw [h,inner_sub_right]
  exact (by unfold score; ring : score v c i x+(⟪v i,y⟫_ℝ-⟪v i,x⟫_ℝ)=score v c i y).le.trans (score_le v c i y)

variable [MeasurableSpace E] [BorelSpace E]
theorem exists_borel_active (v : I → E) (c : I → ℝ) (hv : ∀ i,‖v i‖≤1) :
    ∃ g : E → E, Measurable g ∧ ∀ x,∃ i, g x=v i ∧ poly v c x=score v c i x := by
  classical
  let active (x : E) := Finset.univ.filter (fun i ↦ poly v c x=score v c i x)
  have hmeas : Measurable active := by
    apply measurable_finset_iff.mpr
    intro i
    change Measurable (fun x ↦ i∈Finset.univ.filter (fun j ↦ poly v c x=score v c j x))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact measurableSet_setOfPred.mp (measurableSet_eq_fun (poly_lip v c hv).continuous.measurable
      (((innerSL ℝ (v i)).continuous.add continuous_const).measurable))
  let order := Fintype.equivFin I
  let chooseVec (s : Finset I) : E := if h : (s.image order).Nonempty then
    v (order.symm ((s.image order).min' h)) else 0
  have hchoice : Measurable chooseVec := measurable_of_finite _
  refine ⟨chooseVec ∘ active,hchoice.comp hmeas,fun x ↦ ?_⟩
  obtain ⟨i,hi⟩ := poly_attained v c x
  have hn : (active x).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have him := hn.image order
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.min'_mem ((active x).image order) him)
  exact ⟨j,by simp only [Function.comp_apply,chooseVec,dite_eq_left him,← he,Equiv.symm_apply_apply],
    (Finset.mem_filter.mp hj).2⟩

theorem exists_finite_selector {J : Type*} [Fintype J] (v : I → E) (c : I → ℝ) (hv : ∀ i,‖v i‖≤1)
    (x : J → E) (ids : J → I) (hx : Function.Injective x) (hact : ∀ j,poly v c (x j)=score v c (ids j) (x j)) :
    ∃ g : E → E, Measurable g ∧ (∀ j,g (x j)=v (ids j)) ∧
      (∀ y,‖g y‖≤1 ∧ ∀ z,poly v c y+⟪g y,z-y⟫_ℝ≤poly v c z) := by
  classical
  obtain ⟨g,hg,ha⟩ := exists_borel_active v c hv
  let T := Set.range x
  let pick (y : E) : E := if h : y∈T then v (ids h.choose) else g y
  have hpick (y : E) : ∃ i,pick y=v i ∧ poly v c y=score v c i y := by
    by_cases h : y∈T
    · exact ⟨ids h.choose,by simp [pick,h],by simpa only [h.choose_spec] using hact h.choose⟩
    · simpa only [pick,dite_eq_right h] using ha y
  refine ⟨pick,?_,?_,fun y ↦ ?_⟩
  · apply measurable_of_measurable_on_compl_finite T (Set.finite_range x)
    have he : Tᶜ.domRestrict pick=Tᶜ.domRestrict g := funext (fun y ↦ by
      change pick y=g y; simp only [pick,dite_eq_right (show (y:E)∉T from y.2)])
    rw [he]
    exact hg.comp measurable_subtype_coe
  · intro j
    have h : x j∈T := ⟨j,rfl⟩
    simp only [pick,dite_eq_left h,hx h.choose_spec]
  · obtain ⟨i,hi,h⟩ := hpick y
    rw [hi]
    exact ⟨hv i,poly_support v c h⟩

end LastIterate.Dimension
