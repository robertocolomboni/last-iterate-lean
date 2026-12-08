module
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-! Perturbing the forecast center in the comparison of two chords. -/
@[expose] public section
namespace LastIterate.Panel.Commit
open Set NormedSpace
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_unit_le (a : E) : ‖normalize a‖ ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (norm_normalize h).le

theorem unit_move (a b : E) : ‖b‖ * ‖normalize a - normalize b‖ ≤ 2*‖a-b‖ := by
  have he : ‖b‖ • (normalize a - normalize b) =
      (‖b‖-‖a‖) • normalize a + (a-b) := by
    rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]; abel
  calc ‖b‖ * ‖normalize a - normalize b‖ = ‖‖b‖ • (normalize a - normalize b)‖ := by simp [norm_smul]
       _ ≤ |‖b‖-‖a‖| * ‖normalize a‖ + ‖a-b‖ := by
         rw [he]; simpa only [norm_smul, Real.norm_eq_abs] using
           norm_add_le ((‖b‖-‖a‖) • normalize a) (a-b)
       _ ≤ |‖a‖-‖b‖| + ‖a-b‖ := by
         rw [abs_sub_comm ‖a‖]; gcongr; exact mul_le_of_le_one_right (abs_nonneg _) (norm_unit_le _)
       _ ≤ 2*‖a-b‖ := by linarith only [abs_norm_sub_norm_le a b]

noncomputable def angle (c w a : E) : ℝ :=
  max 0 ⟪normalize (c-w), normalize (c-a)⟫

theorem angle_nonneg (c w a : E) : 0 ≤ angle c w a := le_max_left _ _

theorem angle_le_one (c w a : E) : angle c w a ≤ 1 := by
  apply max_le zero_le_one
  exact (real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_unit_le _)).trans (norm_unit_le _))

theorem inner_unit_move (v v' u u' : E) (hv' : ‖v'‖≤1) (hu : ‖u‖≤1) :
    ⟪v,u⟫ ≤ ⟪v',u'⟫ + ‖v-v'‖ + ‖u-u'‖ := by
  have h₁ := (real_inner_le_norm (v-v') u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have h₂ := (real_inner_le_norm v' (u-u')).trans (mul_le_of_le_one_left (norm_nonneg _) hv')
  rw [inner_sub_left] at h₁; rw [inner_sub_right] at h₂; linarith

theorem angle_move {c q w a : E} {e : ℝ}
    (hw : ‖normalize (c-w) - normalize (q-w)‖ ≤ e)
    (ha : ‖normalize (c-a) - normalize (q-a)‖ ≤ e) :
    angle c w a ≤ angle q w a + 2*e := by
  apply max_le
  · linarith only [angle_nonneg q w a, (norm_nonneg _).trans hw]
  · have h := inner_unit_move (normalize (c-w)) _ _ (normalize (q-a)) (norm_unit_le (q-w)) (norm_unit_le (c-a))
    have h' : ⟪normalize (q-w), normalize (q-a)⟫ ≤ angle q w a := le_max_right .. 
    linarith only [h,hw,ha,h']

noncomputable def score (U : Set E) (c w : E) : ℝ :=
  sSup (angle c w '' U)

theorem bounded_angles (U : Set E) (c w : E) : BddAbove (angle c w '' U) :=
  ⟨1, by rintro _ ⟨a,_,rfl⟩; exact angle_le_one ..⟩

theorem score_move {U : Set E} (hne : U.Nonempty) {c q w : E} {e : ℝ}
    (hw : ‖normalize (c-w) - normalize (q-w)‖ ≤ e)
    (ha : ∀ a∈U, ‖normalize (c-a) - normalize (q-a)‖ ≤ e) :
    score U c w ≤ score U q w + 2*e := by
  apply csSup_le (hne.image _)
  rintro _ ⟨a,ha',rfl⟩
  exact (angle_move hw (ha a ha')).trans (by
    gcongr; exact le_csSup (bounded_angles U q w) (mem_image_of_mem _ ha'))

end LastIterate.Panel.Commit
