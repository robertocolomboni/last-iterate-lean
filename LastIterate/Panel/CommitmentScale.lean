module
public import LastIterate.Panel.CommitLists

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Panel.Commit
open Real
theorem certificate_level {d : ℕ} (hd : 0<d) {L h u C a b κ : ℝ}
    (hh : 0<h) (hC : 0<C) (hb : 0<b) (hκ : 0<κ)
    (hspacing : h≤b*L/d) (hconf : a*log (exp 1*d)≤u)
    (hcertificate : C*u/h≤κ/sqrt d) :
    (C*a/(b*κ))*((d:ℝ)*sqrt d)*log (exp 1*d) ≤ L := by
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hs := sqrt_pos.mpr hd'
  have hcross := (div_le_div_iff₀ hh hs).mp hcertificate
  have hsize := (le_div_iff₀ hd').mp hspacing
  apply (le_of_mul_le_mul_right (a:=b*κ) (by calc
    (C*a/(b*κ))*((d:ℝ)*sqrt d)*log (exp 1*d)*(b*κ)
        = C*(a*log (exp 1*d))*sqrt d*d := by field_simp
    _ ≤ C*u*sqrt d*d := by gcongr
    _ ≤ κ*h*d := mul_le_mul_of_nonneg_right hcross hd'.le
    _ ≤ L*(b*κ) := by nlinarith only [mul_le_mul_of_nonneg_left hsize hκ.le]) (mul_pos hb hκ))

open Set MeasureTheory
/-- Use the actual predictable representative. When 16B²/h is certified
below the cone tolerance, its score meets that tolerance, and paying this
sufficient condition forces the stated level. -/
theorem certified_window {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
    {H : Set E} {F : E → ℝ} (o : ProxObjective H F) (past : Ω → PastLists E) (hm : Measurable past)
    {d : ℕ} (hd : 0<d) {L h B a b κ : ℝ} (hh : 0<h) (hb : 0<b) (hκ : 0<κ)
    (hspacing : h≤b*L/d) (hconf : a*log (exp 1*d)≤B^2)
    (hcertificate : 16*B^2/h≤κ/sqrt d) :
    (16*a/(b*κ))*((d:ℝ)*sqrt d)*log (exp 1*d) ≤ L ∧
    ∃ rep : Ω → E, Measurable rep ∧ ∀ (ω : Ω) (x : E) (J : ℕ) (η : ℝ),
      let p := (past ω).2
      0<J → 0<η → 1≤B → 8*B^2≤h → p.1∈H → (∀ i, p.2.1 i∈H) → (∀ i, p.2.2 i∈H) →
      supportSlope H F p.1 ≤ B/sqrt J → ‖x-p.1‖ ≤ B*η*sqrt J →
      (∀ y∈convexHull ℝ (range p.2.1) ∪ range p.2.2, F y ≤ F p.1-η*h/2) →
      score (convexHull ℝ (range p.2.2)) x (rep ω) ≤
        sInf (score (convexHull ℝ (range p.2.2)) x '' convexHull ℝ (range p.2.1)) + κ/sqrt d := by
  obtain ⟨rep,hm',hc⟩ := cross_commit_predictable o past hm
  refine ⟨certificate_level hd hh (by norm_num) hb hκ hspacing hconf hcertificate,rep,hm',?_⟩
  intro ω x J η p hJ hη hB hroom h₀ h₁ h₂ h₃ h₄ h₅
  exact ((hc ω).2.2 x J B h η hJ hη hB hroom h₀ h₁ h₂ h₃ h₄ h₅).trans
    (add_le_add_right hcertificate _)
end LastIterate.Panel.Commit
